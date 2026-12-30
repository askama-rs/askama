// The file is shared across many crates, not all have this feature.
// If they don't then the tests won't be compiled in, but that's OK, because they are executed at
// least in the crate `askama`. There's no need to run the test multiple times.
#![allow(unexpected_cfgs)]

use core::{fmt, mem, str};

use crate::ascii_str::{AsciiChar, AsciiStr};

#[allow(unused)]
pub(crate) fn write_escaped_str<D: fmt::Write>(mut dest: D, src: &str) -> fmt::Result {
    let mut escaped_buf = ESCAPED_BUF_INIT;
    let mut start = 0;

    let (chunks, trail) = src.as_bytes().as_chunks::<CHUNK_LEN>();
    for (chunk_idx, chunk) in chunks.iter().enumerate() {
        if needs_escaping(*chunk) {
            dest = escape_chunk(dest, src, &mut escaped_buf, &mut start, chunk_idx, chunk)?;
        }
    }

    dest = escape_chunk(dest, src, &mut escaped_buf, &mut start, chunks.len(), trail)?;
    write_str_if_nonempty(dest, &src[start..])?;
    Ok(())
}

/// Does any byte in `chunk` represent a codepoint that needs escaping in XML / HTML?
#[inline(always)]
fn needs_escaping(chunk: [u8; CHUNK_LEN]) -> bool {
    // This is just `chunk.into_iter().any(|c| CHARS.contains(c))`.
    let mut accu = [false; CHUNK_LEN];
    for needle in CHARS {
        for (i, c) in chunk.into_iter().enumerate() {
            accu[i] |= c == needle;
        }
    }
    accu != [false; CHUNK_LEN]
}

#[inline(always)]
fn escape_chunk<D: fmt::Write>(
    mut dest: D,
    src: &str,
    escaped_buf: &mut [AsciiChar; ESCAPED_BUF_LEN],
    start: &mut usize,
    chunk_idx: usize,
    chunk: &[u8],
) -> Result<D, fmt::Error> {
    let chunk_start = chunk_idx * CHUNK_LEN;
    for (idx, &byte) in chunk.iter().enumerate() {
        let Some(escaped) = get_escaped(byte) else {
            continue;
        };
        [
            escaped_buf[ESCAPED_BUF_REPL],
            escaped_buf[ESCAPED_BUF_REPL + 1],
        ] = escaped;

        let end = chunk_start + idx;
        let start = mem::replace(start, end + 1);
        dest = write_str_if_nonempty(dest, &src[start..end])?;

        dest.write_str(AsciiStr::from_slice(
            &escaped_buf[..ESCAPED_BUF_LEN_UNPADDED],
        ))?;
    }
    Ok(dest)
}

/// Examine this many bytes in [`write_escaped_str()`] at once.
const CHUNK_LEN: usize = const {
    let len = size_of::<usize>();
    if len >= 8 { len } else { 8 }
};

#[allow(unused)]
pub(crate) fn write_escaped_char(mut dest: impl fmt::Write, c: char) -> fmt::Result {
    if !c.is_ascii() {
        dest.write_char(c)
    } else if let Some(escaped) = get_escaped(c as u8) {
        let mut escaped_buf = ESCAPED_BUF_INIT;
        [
            escaped_buf[ESCAPED_BUF_REPL],
            escaped_buf[ESCAPED_BUF_REPL + 1],
        ] = escaped;
        dest.write_str(AsciiStr::from_slice(
            &escaped_buf[..ESCAPED_BUF_LEN_UNPADDED],
        ))
    } else {
        // RATIONALE: `write_char(c)` gets optimized if it is known that `c.is_ascii()`
        dest.write_char(c)
    }
}

/// Returns the decimal representation of the codepoint if the character needs HTML escaping.
#[inline]
fn get_escaped(byte: u8) -> Option<[AsciiChar; 2]> {
    if let MIN_CHAR..=MAX_CHAR = byte {
        let entry = TABLE.0[(byte - MIN_CHAR) as usize];
        (entry != UNESCAPED).then_some(entry)
    } else {
        None
    }
}

#[inline]
fn write_str_if_nonempty<D: fmt::Write>(mut output: D, input: &str) -> Result<D, fmt::Error> {
    if !input.is_empty() {
        output.write_str(input)?;
    }
    Ok(output)
}

/// List of characters that need HTML escaping, not necessarily in ordinal order.
const CHARS: [u8; 5] = *br#""&'<>"#;

/// The character with the lowest codepoint that needs HTML escaping.
const MIN_CHAR: u8 = {
    let mut v = u8::MAX;
    let mut i = 0;
    while i < CHARS.len() {
        if v > CHARS[i] {
            v = CHARS[i];
        }
        i += 1;
    }
    v
};

/// The character with the highest codepoint that needs HTML escaping.
const MAX_CHAR: u8 = {
    let mut v = u8::MIN;
    let mut i = 0;
    while i < CHARS.len() {
        if v < CHARS[i] {
            v = CHARS[i];
        }
        i += 1;
    }
    v
};

/// Number of codepoints between the lowest and highest character that needs escaping, incl.
const CHAR_RANGE: usize = (MAX_CHAR - MIN_CHAR + 1) as usize;

/// Table of decimal representations of codepoints that need escaping, or `[UNESCAPED; CHAR_RANGE]`.
#[repr(align(64))]
struct Table([[AsciiChar; 2]; CHAR_RANGE]);

/// For characters that need HTML escaping, the codepoint is formatted as decimal digits,
/// otherwise `b"\0\0"`. Starting at [`MIN_CHAR`].
const TABLE: &Table = &{
    let mut table = Table([UNESCAPED; CHAR_RANGE]);
    let mut i = 0;
    while i < CHARS.len() {
        let c = CHARS[i];
        table.0[c as u32 as usize - MIN_CHAR as usize] = AsciiChar::two_digits(c as u32);
        i += 1;
    }
    table
};

const UNESCAPED: [AsciiChar; 2] = AsciiStr::new_sized("");

// RATIONALE: llvm generates better code if the buffer is register sized.
/// The unpadded escape sequence with placeholders for two digits `0..=9`.
const ESCAPED_BUF_INIT_UNPADDED: &str = "&#__;";
/// Length (in bytes) of [`ESCAPED_BUF_INIT_UNPADDED`].
const ESCAPED_BUF_LEN_UNPADDED: usize = ESCAPED_BUF_INIT_UNPADDED.len();
/// The size of the buffer to allocate, incl. padding with NUL.
const ESCAPED_BUF_LEN: usize = ESCAPED_BUF_LEN_UNPADDED.next_power_of_two();
/// [`ESCAPED_BUF_INIT_UNPADDED`] appended with NULs to a length of [`ESCAPED_BUF_LEN`].
const ESCAPED_BUF_INIT: [AsciiChar; ESCAPED_BUF_LEN] =
    AsciiStr::new_sized(ESCAPED_BUF_INIT_UNPADDED);
/// First placeholder position in [`ESCAPED_BUF_INIT_UNPADDED`].
const ESCAPED_BUF_REPL: usize = {
    let mut i = 0;
    while ESCAPED_BUF_INIT_UNPADDED.as_bytes()[i] != b'_' {
        i += 1;
    }
    assert!(ESCAPED_BUF_INIT_UNPADDED.as_bytes()[i + 1] == b'_');
    i
};

#[cfg(test)]
mod tests {
    #[cfg(feature = "alloc")]
    use super::*;

    #[test]
    #[cfg(feature = "alloc")]
    fn test_simple_html_string_escaping() {
        extern crate alloc;

        let mut buf = alloc::string::String::new();
        write_escaped_str(&mut buf, "<script>").unwrap();
        assert_eq!(buf, "&#60;script&#62;");

        buf.clear();
        write_escaped_str(&mut buf, "s<crip>t").unwrap();
        assert_eq!(buf, "s&#60;crip&#62;t");

        buf.clear();
        write_escaped_str(&mut buf, "s<cripcripcripcripcripcripcripcripcripcrip>t").unwrap();
        assert_eq!(buf, "s&#60;cripcripcripcripcripcripcripcripcripcrip&#62;t");
    }
}
