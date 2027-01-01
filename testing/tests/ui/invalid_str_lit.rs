// Ensures that invalid string literals don't panic.

use askama::Template;

#[derive(Template)]
#[template(source = "{{&'	'}}", ext = "txt")]
struct A;

fn main() {}
