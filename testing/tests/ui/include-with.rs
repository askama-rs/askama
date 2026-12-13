use askama::Template;

#[derive(Template)]
#[template(
    ext = "html",
    source = r#"{% include "include-with.html" with title = "a" with n = 1 with title = "b" %}"#
)]
struct DuplicateVariable;

#[derive(Template)]
#[template(
    ext = "html",
    source = r#"{% include "include-with.html" with title = "a", n = 1 %}"#
)]
struct CommaSeparated;

#[derive(Template)]
#[template(ext = "html", source = r#"{% include "include-with.html" with n = %}"#)]
struct MissingValue;

#[derive(Template)]
#[template(
    ext = "html",
    source = r#"{% include "include-block-page.html" block a block b with value = 1 %}"#
)]
struct DuplicateBlock;

fn main() {
}
