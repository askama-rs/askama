use askama::Template;

#[test]
fn test_macro() {
    #[derive(Template)]
    #[template(path = "macro.html")]
    struct MacroTemplate<'a> {
        s: &'a str,
    }

    let t = MacroTemplate { s: "foo" };
    assert_eq!(t.render().unwrap(), "12foo foo foo34foo foo5");
}

#[test]
fn test_macro_no_args() {
    #[derive(Template)]
    #[template(path = "macro-no-args.html")]
    struct MacroNoArgsTemplate;

    let t = MacroNoArgsTemplate;
    assert_eq!(t.render().unwrap(), "11the best thing111we've ever done11");
}

#[test]
fn test_import() {
    #[derive(Template)]
    #[template(path = "import.html")]
    struct ImportTemplate<'a> {
        s: &'a str,
    }

    let t = ImportTemplate { s: "foo" };
    assert_eq!(t.render().unwrap(), "foo foo foo");
}

#[test]
fn test_nested() {
    #[derive(Template)]
    #[template(path = "deep-nested-macro.html")]
    struct NestedTemplate;

    let t = NestedTemplate;
    assert_eq!(t.render().unwrap(), "foo");
}

#[test]
fn test_deep_import() {
    #[derive(Template)]
    #[template(path = "deep-import-parent.html")]
    struct DeepImportTemplate;

    let t = DeepImportTemplate;
    assert_eq!(t.render().unwrap(), "foo");
}

#[test]
fn test_short_circuit() {
    #[derive(Template)]
    #[template(path = "macro-short-circuit.html")]
    struct ShortCircuitTemplate {}

    let t = ShortCircuitTemplate {};
    assert_eq!(t.render().unwrap(), "truetruetruefalsetruetrue");
}

#[test]
fn test_nested_macro_with_args() {
    #[derive(Template)]
    #[template(path = "nested-macro-args.html")]
    struct NestedMacroArgsTemplate {}

    let t = NestedMacroArgsTemplate {};
    assert_eq!(t.render().unwrap(), "first second");
}

#[test]
fn test_include_in_macro_block() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test_macro() -%}
    {%- include "foo.html" -%}
{%- endmacro -%}
{%- call test_macro() %}{%- endcall -%}
        "#,
        ext = "txt"
    )]
    struct IncludeInMacroBlock;
    let x = IncludeInMacroBlock {};
    assert_eq!(x.render().unwrap(), "foo.html");
}

#[test]
fn test_macro_caller_context_is_declaration_site() {
    #[derive(Template)]
    #[template(
        ext = "html",
        source = r#"
{%- import "macro-with-caller.html" as parentscope -%}
{%- call parentscope::outer() -%}
    {%- call parentscope::intermediate() -%}{%- endcall -%}
{%- endcall -%}
    "#
    )]
    struct CallsiteContextIsDeclarationSiteTemplate {}

    let t = CallsiteContextIsDeclarationSiteTemplate {};
    assert_eq!(t.render().unwrap(), "<div>intermediatecontent</div>");
}

#[test]
fn str_cmp() {
    #[derive(Template)]
    #[template(path = "macro-import-str-cmp.html")]
    struct StrCmpTemplate;

    let t = StrCmpTemplate;
    assert_eq!(t.render().unwrap(), "AfooBotherCneitherD");
}

#[test]
fn test_macro_self_arg() {
    #[derive(Template)]
    #[template(path = "macro-self-arg.html")]
    struct MacroSelfArgTemplate<'a> {
        s: &'a str,
    }

    let t = MacroSelfArgTemplate { s: "foo" };
    assert_eq!(t.render().unwrap(), "foo");
}

#[test]
// We check that it's always the correct values passed to the
// expected argument.
fn test_named_argument() {
    #[derive(Template)]
    #[template(
        source = "{%- macro thrice(param1, param2) -%}
{{ param1 }} {{ param2 }}
{% endmacro -%}

{%- call thrice(param1=2, param2=3) -%}{%- endcall -%}
{%- call thrice(param2=3, param1=2) -%}{%- endcall -%}
{%- call thrice(3, param2=2) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroNamedArg;

    assert_eq!(
        MacroNamedArg.render().unwrap(),
        "\
2 3
2 3
3 2
"
    );
}

#[test]
fn test_only_named_argument() {
    #[derive(Template)]
    #[template(
        source = r#"{% macro button(label) %}
{{- label -}}
{% endmacro %}

{%- call button(label="hi") -%}{%- endcall -%}
"#,
        ext = "html"
    )]
    struct OnlyNamedArgument;

    assert_eq!(OnlyNamedArgument.render().unwrap(), "hi");
}

// Check for trailing commas.
#[test]
fn test_trailing_comma() {
    #[derive(Template)]
    #[template(
        source = r#"{% macro button(label , ) %}
{{- label -}}
{% endmacro %}
{%- macro button2(label ,) %}
{% endmacro %}
{%- macro button3(label,) %}
{% endmacro %}
{%- macro button4(label, ) %}
{% endmacro %}
{%- macro button5(label ) %}
{% endmacro %}

{%- call button(label="hi" , ) -%}{%- endcall -%}
{%- call button(label="hi" ,) -%}{%- endcall -%}
{%- call button(label="hi",) -%}{%- endcall -%}
{%- call button(label="hi", ) -%}{%- endcall -%}
{%- call button(label="hi" ) -%}{%- endcall -%}
"#,
        ext = "html"
    )]
    struct TrailingComma;

    assert_eq!(TrailingComma.render().unwrap(), "hihihihihi");
}

#[test]
fn test_default_value() {
    #[derive(Template)]
    #[template(
        source = "{%- macro thrice(param1=0, param2=1) -%}
{{ param1 }} {{ param2 }}
{% endmacro -%}

{%- call thrice() -%}{%- endcall -%}
{%- call thrice(param1=4) -%}{%- endcall -%}
{%- call thrice(param2=4) -%}{%- endcall -%}
{%- call thrice(param2=4, param1=5) -%}{%- endcall -%}
{%- call thrice(4) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroDefaultValue;

    assert_eq!(
        MacroDefaultValue.render().unwrap(),
        "0 1\n4 1\n0 4\n5 4\n4 1\n"
    );
}

// This test ensures that the mix of named argument and default value generates
// the expected result.
#[test]
fn test_default_value2() {
    #[derive(Template)]
    #[template(
        source = "{%- macro thrice(param1=0, param2=1, param3=2) -%}
{{ param1 }} {{ param2 }} {{ param3 }}
{% endmacro -%}

{%- call thrice(4, param3=5) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroDefaultValue2;

    assert_eq!(MacroDefaultValue2.render().unwrap(), "4 1 5\n");
}

// This test ensures that we can use the macro arguments as default value.
#[test]
fn test_default_value3() {
    #[derive(Template)]
    #[template(
        source = "{%- macro thrice(a=1, b=a + 1, c=a + b + 2) -%}
{{ a }} {{ b }} {{ c }}
{% endmacro -%}

{%- call thrice() -%}{%- endcall -%}
{%- call thrice(b=6) -%}{%- endcall -%}
{%- call thrice(c=3) -%}{%- endcall -%}
{%- call thrice(a=3) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroDefaultValue3;

    assert_eq!(
        MacroDefaultValue3.render().unwrap(),
        "1 2 5\n1 6 9\n1 2 3\n3 4 9\n"
    );
}

// This test a caller expression with expressions in the arguments.
#[test]
fn test_caller_expr() {
    #[derive(Template)]
    #[template(
        source = "{%- macro thrice(a, b, c) -%}
{{caller(a+10,b - 10,a+b+c)}}
{% endmacro -%}
{%- call(a,b,c) thrice(10,11,13) -%}{{a}} {{b}} {{c + 1}}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroCallerExpr;
    assert_eq!(MacroCallerExpr.render().unwrap(), "20 1 35\n");
}

#[test]
fn test_caller_in_macro_call_before_caller() {
    #[derive(Template)]
    #[template(
        source = r#"
            {%- macro test2() -%}
                a
                {{- caller() -}}
            {%- endmacro -%}
            {%- macro test() -%}
               {%- call test2() -%}b{%- endcall -%}
               {{- caller() -}}
            {%- endmacro -%}
            {%- call test() -%}{%- call test2() -%}b{%- endcall -%}{%- endcall -%}
        "#,
        ext = "txt"
    )]
    struct CallerWithMacro;
    assert_eq!(CallerWithMacro.render().unwrap(), "abab");
}

#[test]
fn test_caller_in_caller() {
    #[derive(Template)]
    #[template(
        source = r#"
        {%- macro test2() -%}
            {{ caller("bb") }}
        {%- endmacro -%}
        {%- macro test() -%}
            {{ caller("a") }}
            {%- call(b) test2() -%}
                five: {{ b }}
            {%~ endcall -%}
        {%- endmacro -%}
        {%- macro test3() -%}
            {{ caller("cc") }}
        {%- endmacro -%}
        {%- macro test4() -%}
            {{ caller("dd") }}
        {%- endmacro -%}
        {%- call(a) test() -%}
            {%- call(b) test2() -%}
                one: {{ b }}
            {%~ endcall -%}
            {%- call(b) test3() -%}
                two: {{ b }}
                {%~ call(b) test4() -%}
                    three: {{ b }}
                {%~ endcall -%}
            {%- endcall -%}
            four: {{ a }}
        {%~ endcall -%}
        "#,
        ext = "txt"
    )]
    struct CallerInCaller;
    assert_eq!(
        CallerInCaller.render().unwrap(),
        "one: bb\ntwo: cc\nthree: dd\nfour: a\nfive: bb\n"
    );
}

// This test ensures that we can use declared variables as default value for
// macro arguments.
#[test]
fn test_default_value4() {
    #[derive(Template)]
    #[template(
        source = "{% let x = 12 %}
{%- macro thrice(a=x, b=y) -%}
{{ a }} {{ b }}
{% endmacro -%}

{%- let y = 4 -%}
{%- call thrice() -%}{%- endcall -%}
{%- call thrice(1) -%}{%- endcall -%}
{%- call thrice(b=1) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroDefaultValue4;

    assert_eq!(MacroDefaultValue4.render().unwrap(), "12 4\n1 4\n12 1\n");
}

// This test ensures that we can macro arguments take precedence over declared
// variables when a macro argument default value is using a variable.
#[test]
fn test_default_value5() {
    #[derive(Template)]
    #[template(
        source = "{% let a = 12 %}
{%- macro thrice(a=3, b=a) -%}
{{ a }} {{ b }}
{% endmacro -%}

{%- call thrice() -%}{%- endcall -%}
{%- call thrice(1) -%}{%- endcall -%}
{%- call thrice(1, 2) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroDefaultValue5;

    assert_eq!(MacroDefaultValue5.render().unwrap(), "3 3\n1 1\n1 2\n");
}

// This test ensures...
// * macro arguments can be named as rust keywords (e.g. "type", "as", "ref", etc.).
// * the keyword is escaped at definition.
// * the keyword is escaped at invocation.
#[test]
fn test_rust_keywords_as_args() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro input(type) -%}
{{ type }}
{% endmacro -%}

{%- call input(1) -%}{%- endcall -%}
{%- call input(type=1) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroRustKwArgs;

    // primarily checking for compilation
    assert_eq!(MacroRustKwArgs.render().unwrap(), "1\n1\n");
}

// This test ensures...
// * macro arguments can be named as rust keywords (e.g. "type", "as", "ref", etc.).
// * the argument has a default value.
// * the keyword is escaped at definition.
// * the keyword is escaped at invocation.
#[test]
fn test_rust_keywords_as_args_with_default() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro input(type=1) -%}
{{ type }}
{% endmacro -%}

{%- call input() -%}{%- endcall -%}
{%- call input(1) -%}{%- endcall -%}
{%- call input(type=1) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroRustKwArgsDefault;

    // primarily checking for compilation
    assert_eq!(MacroRustKwArgsDefault.render().unwrap(), "1\n1\n1\n");
}

// This test ensures...
// * macro arguments can be named as rust keywords (e.g. "type", "as", "ref", etc.).
// * a non-literal expression is given as default
// * the keyword is escaped at definition.
// * the keyword is escaped at invocation.
#[test]
fn test_rust_keywords_as_args_with_default_expr() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro input(type=1+2) -%}
{{ type }}
{% endmacro -%}

{%- call input() -%}{%- endcall -%}
{%- call input(1) -%}{%- endcall -%}
{%- call input(type=1) -%}{%- endcall -%}
",
        ext = "html"
    )]
    struct MacroRustKwArgsDefaultExpr;

    // primarily checking for compilation
    assert_eq!(MacroRustKwArgsDefaultExpr.render().unwrap(), "3\n1\n1\n");
}

// This test ensures that default values can be paths with generics.
#[test]
fn test_macro_default_value_generics() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test(title = Option::<String>::None, b = Option::<u32>::Some(0)) -%}
    {%- if let Some(title) = title -%}
        Title: {{title}}
    {%- endif -%}
    {%- if let Some(b) = b -%}---> {{b}}{% endif -%}
{%- endmacro -%}

{% call test(b = Option::<u32>::Some(3)) %}{% endcall -%}
"#,
        ext = "html"
    )]
    struct Example;

    assert_eq!(Example.render().unwrap(), "---> 3");
}

#[test]
fn test_expr_macro_call_same_ctx() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro samescope(optarg=1+2) -%}
{{ optarg }}
{% endmacro -%}

{{- samescope() -}}
{{- samescope(1) -}}
",
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(ExprMacroCall.render().unwrap(), "3\n1\n");
}

#[test]
fn test_expr_macro_call_imported() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- import "macro.html" as otherscope -%}
{{- otherscope::twice("xxx") -}}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(ExprMacroCall.render().unwrap(), "xxx xxx");
}

#[test]
fn test_expr_macro_call_imported_nested() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- import "nested-macro.html" as otherscope -%}
{{- otherscope::parent() -}}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(ExprMacroCall.render().unwrap(), "foo");
}

#[test]
fn test_expr_macro_call_imported_nested2() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- import "nested-macro-callexpr.html" as otherscope -%}
{% let child1 = "Test: Macros scoped by file" %}
{{- otherscope::parent() -}}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(ExprMacroCall.render().unwrap(), "foo");
}

#[test]
fn test_expr_macro_call_importchain_nested() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- import "macro-import-callexpr.html" as otherscope -%}
{{- otherscope::intermediate() -}}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(ExprMacroCall.render().unwrap(), "foo");
}

#[test]
fn test_expr_macro_call_named_arguments() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro testmacro(arg0 = "-", arg1 = 5) -%}
    {{ arg0 }} | {{ arg1 }};
{%- endmacro -%}
{{- testmacro() }}
{{- testmacro("a") }}
{{- testmacro("b", 1337) }}
{{- testmacro("c", arg1 = 1338) }}
{{- testmacro(arg0 = "d", arg1 = 1339) -}}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(
        ExprMacroCall.render().unwrap(),
        "- | 5;a | 5;b | 1337;c | 1338;d | 1339;"
    );
}

#[test]
fn test_macro_caller_is_defined_check() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro testmacro() -%}
    {%- if caller is defined -%}
        {{- caller() -}}
    {%- else -%}
        no caller defined
    {%- endif -%}
{%- endmacro -%}
{{- testmacro() -}}
{%- call testmacro() -%}|this time with caller{%- endcall -%}
"#,
        ext = "html"
    )]
    struct ExprMacroCall;

    // primarily checking for compilation
    assert_eq!(
        ExprMacroCall.render().unwrap(),
        "no caller defined|this time with caller"
    );
}

// This test ensures that raw lifetimes are correctly handled.
#[test]
fn test_macro_raw_lifetime() {
    macro_rules! test {
        ('r#ignore_me) => {
            "ok"
        };
    }

    #[derive(Template)]
    #[template(source = r##"{{ test!('r#ignore_me) }}"##, ext = "txt")]
    struct Foo;

    assert_eq!(Foo.render().unwrap(), "ok");
}

// Because of how we generated "resolved variables", we had it in two parts:
// first the `(__askama_item` and then `index0)` (with the `.` generated in the
// middle). Of course, doing that in two passes went horribly wrong as you cannot
// generate `Ident` from that.
#[test]
fn test_loop_variable_in_macro_call() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro w(lol) -%}
y: {{ lol -}}
{% endmacro -%}

{%- for x in &[0] -%}
{%- call w(loop.index) %}{% endcall -%}
{% endfor %}"#,
        ext = "txt"
    )]
    struct Foo;

    assert_eq!(Foo.render().unwrap(), "y: 1");
}

#[test]
fn test_weird_call_args_order() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro bug(val1, val2="blob", val3="") -%}
val1: {{val1}}
val2: {{val2}}
val3: {{val3}}
{%- endmacro -%}

{{ bug(val3="c", val1="a") }}"#,
        ext = "txt"
    )]
    struct Foo;
    assert_eq!(Foo.render().unwrap(), "val1: a\nval2: blob\nval3: c");

    #[derive(Template)]
    #[template(
        source = r#"
{%- macro bug(val1, val2, val3="default", val4="") -%}
val1: {{val1}}
val2: {{val2}}
val3: {{val3}}
val4: {{val4}}
{%- endmacro -%}
{{ bug("aa", val4="c", val2="x") }}"#,
        ext = "txt"
    )]
    struct Bar;
    assert_eq!(
        Bar.render().unwrap(),
        "val1: aa\nval2: x\nval3: default\nval4: c"
    );
}

// Goal of these tests is to ensure that the argument info is working as expected.
#[test]
fn test_macro_with_args_type_info() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test(title: Option<u32> = None) -%}
-> {{title|fmt("{:?}")}}
{% endmacro -%}

{% let y = Some(12) -%}
{% call test(y) %}{% endcall -%}
{% call test(x) %}{% endcall -%}
{% call test() %}{% endcall -%}
        "#,
        ext = "txt"
    )]
    struct F {
        x: Option<u32>,
    }

    assert_eq!(
        F { x: Some(4) }.render().unwrap(),
        "-> Some(12)\n-> Some(4)\n-> None\n"
    );
}

#[test]
fn test_macro_with_args_type_info2() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test(entries: &[u32]) -%}
{%- for entry in entries -%}
-> {{entry}}
{% endfor -%}
{% endmacro -%}
{{- test(x.as_slice()) -}}
        "#,
        ext = "txt"
    )]
    struct F {
        x: Vec<u32>,
    }

    assert_eq!(F { x: vec![4, 2] }.render().unwrap(), "-> 4\n-> 2\n");
}

#[test]
fn test_macro_with_args_type_info3() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test(entries: std::vec::Vec<u32>) -%}
{%- for entry in entries -%}
-> {{entry}}
{% endfor -%}
{% endmacro -%}
{{- test(x) -}}
        "#,
        ext = "txt"
    )]
    struct F {
        x: Vec<u32>,
    }
    assert_eq!(F { x: vec![4, 2] }.render().unwrap(), "-> 4\n-> 2\n");
}

#[test]
fn test_macro_with_args_type_info4() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro test(entries: &[Vec<u32>]) -%}
{%- for entry in entries -%}
+>
{%- for sub_entry in entry -%}
-> {{sub_entry}}
{% endfor -%}
{% endfor -%}
{% endmacro -%}

{{- test(x.as_slice()) -}}
        "#,
        ext = "txt"
    )]
    struct F {
        x: Vec<Vec<u32>>,
    }

    assert_eq!(
        F {
            x: vec![vec![4, 2], vec![5, 1]]
        }
        .render()
        .unwrap(),
        "+>-> 4\n-> 2\n+>-> 5\n-> 1\n",
    );
}

// Macro arguments are evaluated in the caller's scope, so an argument named like another
// parameter of the macro must not see that parameter.
#[test]
fn test_args_named_like_params() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro pair(a, b) -%}{{ a }}-{{ b }} {% endmacro -%}
{{ pair(b, a) }}{{ pair(b=a, a=b) }}{% call pair(b, a) %}{% endcall %}
{%- let a = \"a\" -%}{%- let b = \"b\" -%}
{{ pair(b ~ \"\", a ~ \"\") }}{{ pair(b|upper, a|upper) }}",
        ext = "txt"
    )]
    struct ArgsNamedLikeParams<'a> {
        a: &'a str,
        b: &'a str,
    }

    assert_eq!(
        ArgsNamedLikeParams { a: "a", b: "b" }.render().unwrap(),
        "b-a b-a b-a b-a B-A ",
    );

    #[derive(Template)]
    #[template(
        source = "
{%- macro pair(a, b) -%}{{ caller(b, a) }}{% endmacro -%}
{%- call(a, b) pair(\"a\", \"b\") %}{{ a }}-{{ b }}{% endcall %}",
        ext = "txt"
    )]
    struct CallerArgsNamedLikeParams;

    assert_eq!(CallerArgsNamedLikeParams.render().unwrap(), "b-a");
}

// A macro whose arguments all have a type can call itself: the recursive call becomes a method
// call, which sees the macro's arguments and the template's fields.
#[test]
fn test_recursive_macro() {
    struct Node {
        name: &'static str,
        children: Vec<Node>,
    }

    #[derive(Template)]
    #[template(
        source = "
{%- macro tree(node: Node, depth: usize = 0) -%}
    {{ depth }}:{{ node.name }}{{ sep }}
    {%- for child in node.children %}{{ tree(child, depth + 1) }}{% endfor -%}
{%- endmacro -%}
{%- block content %}{{ tree(root) }}{% endblock -%}",
        ext = "html",
        blocks = ["content"]
    )]
    struct Tree {
        root: Node,
        sep: &'static str,
    }

    let leaf = |name| Node {
        name,
        children: vec![],
    };
    let tree = Tree {
        root: Node {
            name: "a<",
            children: vec![
                Node {
                    name: "b",
                    children: vec![leaf("c")],
                },
                leaf("d"),
            ],
        },
        sep: "|",
    };
    assert_eq!(tree.render().unwrap(), "0:a&#60;|1:b|2:c|1:d|");
    assert_eq!(tree.as_content().render().unwrap(), "0:a&#60;|1:b|2:c|1:d|");
}

// Each recursive call passes its `caller` body as a closure. Like an inlined `caller()`, the body
// sees the arguments of the macro it is passed to.
#[test]
fn test_recursive_macro_with_caller() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro list(n: u32) -%}
    [{{ caller() }}{% if *n > 0 %}{% call list(n - 1) %}{{ n }}{{ sep }}{% endcall %}{% endif %}]
{%- endmacro -%}
{%- call list(2) %}x{% endcall -%}",
        ext = "html"
    )]
    struct List {
        sep: &'static str,
    }

    assert_eq!(List { sep: "<" }.render().unwrap(), "[x[1&#60;[0&#60;]]]");
}

// A macro without arguments has all of its arguments typed, so it can call itself too. Only the
// template's fields can end the recursion.
#[test]
fn test_recursive_macro_without_arguments() {
    use std::cell::Cell;

    #[derive(Template)]
    #[template(
        source = "
{%- macro countdown -%}
    {%- if self.tick() %}{{ left.get() }}{{ countdown() }}{% endif -%}
{%- endmacro -%}
{{- countdown() }}",
        ext = "txt"
    )]
    struct Countdown {
        left: Cell<u32>,
    }

    impl Countdown {
        fn tick(&self) -> bool {
            let left = self.left.get();
            self.left.set(left.saturating_sub(1));
            left > 0
        }
    }

    let countdown = Countdown { left: Cell::new(3) };
    assert_eq!(countdown.render().unwrap(), "210");
}

#[test]
fn test_mutually_recursive_imported_macros() {
    #[derive(Template)]
    #[template(
        source = r#"{% import "recursive-macros.html" as m %}{{ m::even(3) }}"#,
        ext = "txt"
    )]
    struct EvenOdd;

    assert_eq!(EvenOdd.render().unwrap(), "eoeo");
}

// A template with blocks is generated in two passes, and the first one only collects variables.
// It must not write the recursive call, or the call would render twice.
#[test]
fn test_recursive_macro_beside_blocks() {
    #[derive(Template)]
    #[template(
        source = "
{%- macro count(n: u32) -%}
    {{ n }}{% if *n > 0 %}{{ count(n - 1) }}{% endif %}
{%- endmacro -%}
{{- count(2) }}{% block tail %}!{% endblock %}",
        ext = "txt"
    )]
    struct WithBlock;

    assert_eq!(WithBlock.render().unwrap(), "210!");

    // The top level of a child template is not rendered at all.
    #[derive(Template)]
    #[template(
        source = r#"{% extends "base.html" %}
{%- macro count(n: u32) -%}
    {{ n }}{% if *n > 0 %}{% call count(n - 1) %}{% endcall %}{% endif %}
{%- endmacro -%}
{% call count(2) %}{% endcall %}
{%- block content %}{{ count(1) }}{% endblock %}"#,
        ext = "txt"
    )]
    struct Child {
        title: &'static str,
    }

    assert_eq!(
        Child { title: "t" }.render().unwrap(),
        "t\n10\nFoo\nCopyright 2017"
    );

    // Outside the block rendered on its own, the call is discarded, and so is the method behind
    // it, which would need a `sep` field.
    #[derive(Template)]
    #[template(
        source = "
{%- macro count(n: u32) -%}
    {{ n }}{{ sep }}{% if *n > 0 %}{{ count(n - 1) }}{% endif %}
{%- endmacro -%}
{{- count(2) }}{% block tail %}!{% endblock %}",
        block = "tail",
        ext = "txt"
    )]
    struct Fragment;

    assert_eq!(Fragment.render().unwrap(), "!");
}

// A macro can use the name of a variable that was passed to it for something else.
#[test]
fn test_macro_reuses_name_of_passed_variable() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro pair(a, b) -%}{{ a }}-{{ b }}{%- endmacro -%}
{%- for b in items %}{{ pair(b, "x") }} {{ pair(b="x", a=b) }} {{ b }} {% endfor %}"#,
        ext = "txt"
    )]
    struct Args {
        items: [u8; 2],
    }

    assert_eq!(
        Args { items: [1, 2] }.render().unwrap(),
        "1-x 1-x 1 2-x 2-x 2 "
    );

    #[derive(Template)]
    #[template(
        source = r#"
{%- macro pair(a, b="x") -%}{{ a }}-{{ b }}{%- endmacro -%}
{%- for b in items %}{{ pair(b) }} {% endfor %}"#,
        ext = "txt"
    )]
    struct DefaultValue {
        items: [u8; 2],
    }

    assert_eq!(DefaultValue { items: [1, 2] }.render().unwrap(), "1-x 2-x ");

    #[derive(Template)]
    #[template(
        source = r#"
{%- macro list(title) -%}
    {% for item in [7, 8] %}{{ title }}:{{ item }} {% endfor %}
{%- endmacro -%}
{%- for item in items %}{{ list(item) }}{% endfor %}"#,
        ext = "txt"
    )]
    struct ForLoop {
        items: [u8; 2],
    }

    assert_eq!(
        ForLoop { items: [1, 2] }.render().unwrap(),
        "1:7 1:8 2:7 2:8 "
    );
}

#[test]
fn test_macro_declares_name_of_passed_variable() {
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro next(n) -%}
    {% let item = "x" %}{{ n }}{{ item }}{% let item = "y" %}{{ n }}{{ item }}
{%- endmacro -%}
{%- for item in items %}{{ next(item) }}{{ item }} {% endfor %}"#,
        ext = "txt"
    )]
    struct Let {
        items: [u8; 2],
    }

    assert_eq!(Let { items: [1, 2] }.render().unwrap(), "1x1y1 2x2y2 ");

    #[derive(Template)]
    #[template(
        source = r#"
{%- macro late(n) -%}
    {% decl item %}{% if n > &1 %}{% let item = "many" %}{% else %}{% let item = "one" %}{% endif -%}
    {{ n }}{{ item }}
{%- endmacro -%}
{%- for item in items %}{{ late(item) }} {% endfor %}"#,
        ext = "txt"
    )]
    struct Late {
        items: [u8; 2],
    }

    assert_eq!(Late { items: [1, 2] }.render().unwrap(), "1one 2many ");

    #[derive(Template)]
    #[template(
        source = r#"
{%- macro show(n, value) -%}
    {% match value %}
        {%- when Ok(item) | Err(item) %}{{ n }}{{ item }}
    {%- endmatch -%}
    {% if let Ok(item) = value %}{{ n }}{{ item }}{% endif -%}
{%- endmacro -%}
{%- for item in items %}{{ show(item, value) }} {% endfor %}"#,
        ext = "txt"
    )]
    struct Patterns {
        items: [u8; 2],
        value: Result<char, char>,
    }

    assert_eq!(
        Patterns {
            items: [1, 2],
            value: Ok('a'),
        }
        .render()
        .unwrap(),
        "1a1a 2a2a "
    );

    // The passed variable can also be the field of a variable, and be passed on.
    #[derive(Template)]
    #[template(
        source = r#"
{%- macro inner(m) -%}{% for item in ["x"] %}{{ m }}{{ item }}{% endfor %}{%- endmacro -%}
{%- macro outer(n) -%}{% for item in ["y"] %}{{ inner(n) }}{{ inner(item) }}{% endfor %}{%- endmacro -%}
{%- for item in items %}{{ outer(item.0) }} {% endfor %}"#,
        ext = "txt"
    )]
    struct Nested {
        items: [(u8,); 2],
    }

    assert_eq!(
        Nested {
            items: [(1,), (2,)],
        }
        .render()
        .unwrap(),
        "1xyx 2xyx "
    );
}
