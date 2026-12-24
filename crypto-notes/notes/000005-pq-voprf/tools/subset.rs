//! Reads Rust with rustc's own lexer and parser, before macros and cfg are expanded.
//! subset code FILE                  prints the file with spaces for comments and _ for strings and characters
//! subset lint MODELS LIB FILE...    refuses what a verified crate may not hold; MODELS are the modelled functions of code/ct
//! subset consts RUSTC-ARGS          prints the value of each constant that rustc computes inside a type: lengths, const arguments, discriminants
#![feature(rustc_private)]
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_parse;
extern crate rustc_session;
extern crate rustc_span;

use rustc_ast::token::{Delimiter, IdentIsRaw, LitKind, Token, TokenKind as T};
use rustc_ast::tokenstream::{DelimSpacing, Spacing, TokenStream, TokenTree};
use rustc_ast::visit::{self, BoundKind, FnKind, Visitor};
use rustc_ast::*;
use rustc_ast_pretty::pprust::{attribute_to_string, expr_to_string, path_to_string};
use rustc_parse::parser::{CommaRecoveryMode, Parser, RecoverColon, RecoverComma};
use rustc_parse::{exp, lexer::StripTokens, new_parser_from_source_str, parse_in, unwrap_or_emit_fatal};
use rustc_session::parse::ParseSess;
use rustc_span::{BytePos, FileName, Span, edition::Edition, kw, sym};

/// Names that need no path, and that depend on the target or are not modelled.
const BANNED: &str = "unsafe dyn async size_of size_of_val align_of align_of_val to_ne_bytes from_ne_bytes to_be to_le from_be from_le f16 f32 f64 f128 isize Drop";
/// No other macros, attributes and library items: others can read the target, the configuration, the path of the file or other files.
const MACROS: &str = "vec alloc::vec matches panic unreachable todo";
const ATTRIBUTES: &str = "#[inline] #[inline(always)] #[inline(never)] #[non_exhaustive] #[must_use] #![no_std] #![forbid(unsafe_code)]";
const DERIVED: &str = "Clone Copy Debug PartialEq Eq";
const LIBRARY: &str = "alloc::vec alloc::vec::Vec alloc::boxed::Box core::mem::replace core::error::Error core::fmt::Display core::fmt::Formatter core::fmt::Result";
/// No bounds on these traits.
const COMPARE: &str = "Clone Copy PartialEq Eq PartialOrd Ord";
const TESTS: &str = "\n#[cfg(test)]\nmod tests {";

fn listed(list: &str, x: &str) -> bool {
    list.split(' ').any(|y| x == y)
}
fn names(p: &Path) -> Vec<String> {
    p.segments.iter().filter(|s| s.ident.name != kw::PathRoot).map(|s| s.ident.to_string()).collect()
}
fn last(p: &Path) -> String {
    names(p).pop().unwrap_or_default()
}

struct Lint<'a> {
    sess: &'a ParseSess,
    models: &'a str,
    /// The places of the allowed attributes, and of the allowed calls of avx2! and avx512!.
    seen: Vec<BytePos>,
    in_field: bool,
}

impl<'a> Lint<'a> {
    fn refuse(&self, at: Span, why: impl Into<String>) {
        self.sess.dcx().span_err(at, why.into());
    }
    /// Whether the path leads out of the verified crates. It must then name a listed item, or a part of one.
    fn foreign(&self, at: Span, path: &[String]) -> bool {
        if path.windows(2).any(|p| p[0] == "vec" && p[1] != "Vec") {
            self.refuse(at, "of the module vec, only Vec is among the allowed paths");
        }
        let Some(i) = path.iter().position(|s| listed("core alloc std sylvanite_ct", s)) else { return false };
        let ok = match &path[i..] {
            [ct, f] if ct == "sylvanite_ct" => listed(self.models, f),
            p => listed(LIBRARY, &p[..p.len().min(3)].join("::")),
        };
        if !ok {
            self.refuse(at, "not among the allowed paths: LIBRARY in tools/subset.rs, and the functions of lean/Sylvanite/TCB/Model");
        }
        true
    }
    fn imports(&self, tree: &UseTree, above: &[String], private: bool) {
        let path = [above, &names(&tree.prefix)].concat();
        let at = tree.prefix.span;
        if let UseTreeKind::Nested { items, .. } = &tree.kind {
            return items.iter().for_each(|(t, _)| self.imports(t, &path, private));
        }
        let foreign = self.foreign(at, &path) || path.iter().any(|s| s == "vec" || listed(self.models, s));
        if !foreign && !path.first().is_some_and(|s| listed("crate self super", s) || s.starts_with("sylvanite_")) {
            self.refuse(at, "this import must start with crate, self, super or the name of a crate, so that it cannot rename an item of the prelude");
        }
        if foreign && !(private && matches!(tree.kind, UseTreeKind::Simple(None))) {
            self.refuse(at, "an item of core, alloc or sylvanite_ct cannot be imported with pub, as or *");
        }
        if matches!(tree.kind, UseTreeKind::Simple(Some(new)) if listed(MACROS, new.as_str())) {
            self.refuse(at, "an import cannot take the name of a macro");
        }
    }
    /// Reads the arguments of a macro as code, inside these brackets.
    fn arguments(&mut self, mac: &MacCall, skip: usize, delim: Delimiter) {
        let inner = TokenStream::new(mac.args.tokens.iter().skip(skip).cloned().collect());
        let spacing = DelimSpacing::new(Spacing::Alone, Spacing::Alone);
        let whole = TokenStream::new(vec![TokenTree::Delimited(mac.args.dspan, spacing, delim, inner)]);
        match parse_in(self.sess, whole, "macro arguments", |p| p.parse_expr()) {
            Ok(e) => self.visit_expr(Box::leak(e)),
            Err(e) => _ = e.emit(),
        }
    }
    fn matches(&mut self, mac: &MacCall) {
        let parts = parse_in(self.sess, mac.args.tokens.clone(), "macro arguments", |p| {
            let e = p.parse_expr()?;
            p.expect(exp!(Comma))?;
            let pat = p.parse_pat_no_top_guard(None, RecoverComma::No, RecoverColon::No, CommaRecoveryMode::EitherTupleOrPipe)?;
            let guard = if p.eat_keyword(exp!(If)) { Some(p.parse_expr()?) } else { None };
            _ = p.eat(exp!(Comma));
            Ok((e, pat, guard))
        });
        match parts {
            Ok(parts) => {
                let (e, pat, guard) = Box::leak(Box::new(parts));
                self.visit_pat(pat);
                [Some(&*e), guard.as_ref()].into_iter().flatten().for_each(|e| self.visit_expr(e));
            }
            Err(e) => _ = e.emit(),
        }
    }
}

impl<'a> Visitor<'a> for Lint<'_> {
    fn visit_attribute(&mut self, a: &'a Attribute) {
        let text = attribute_to_string(a);
        let derived = text.strip_prefix("#[derive(").and_then(|t| t.strip_suffix(")]"));
        if a.is_doc_comment() || listed(ATTRIBUTES, &text) || derived.is_some_and(|d| d.split(',').all(|t| listed(DERIVED, t.trim()))) {
            self.seen.push(a.span.lo());
        }
    }
    fn visit_item(&mut self, item: &'a Item) {
        match &item.kind {
            ItemKind::Use(tree) => {
                item.attrs.iter().for_each(|a| self.visit_attribute(a));
                return self.imports(tree, &[], matches!(item.vis.kind, VisibilityKind::Inherited));
            }
            ItemKind::ExternCrate(None, name) if name.as_str() == "alloc" => (),
            ItemKind::Enum(_, g, _) | ItemKind::Struct(_, g, _)
                if item.attrs.iter().any(|a| a.has_name(sym::derive)) && g.params.iter().any(|p| matches!(p.kind, GenericParamKind::Type { .. })) =>
            {
                self.refuse(item.span, "derive is not allowed on a type with type parameters, since it adds bounds such as T: Clone")
            }
            ItemKind::Const(_) | ItemKind::Fn(_) | ItemKind::Mod(..) | ItemKind::TyAlias(_) | ItemKind::Enum(..) | ItemKind::Struct(..) | ItemKind::Trait(_) => (),
            // Clone returns its argument.
            ItemKind::Impl(i) if i.of_trait.as_ref().is_some_and(|t| last(&t.trait_ref.path) == "Clone") => {
                let copies = matches!(&i.items[..], [f] if matches!(&f.kind, AssocItemKind::Fn(f) if matches!(
                    f.body.as_ref().map(|b| &b.stmts[..]), Some([Stmt { kind: StmtKind::Expr(e), .. }]) if expr_to_string(e) == "*self")));
                if !copies {
                    self.refuse(item.span, "Clone must be derived, or return *self");
                }
            }
            ItemKind::Impl(_) => (),
            _ => self.refuse(item.span, "this kind of item is not allowed in a verified crate"),
        }
        let alias = self.in_field || matches!(item.kind, ItemKind::TyAlias(_));
        let before = std::mem::replace(&mut self.in_field, alias);
        visit::walk_item(self, item);
        self.in_field = before;
    }
    fn visit_fn(&mut self, kind: FnKind<'a>, _: &AttrVec, _: Span, _: NodeId) {
        // The macros of code/ct/src/cpu.rs, as the whole body of a function only; extract.py compares their expansions.
        if let FnKind::Fn(_, _, f) = kind
            && let Some([Stmt { kind: StmtKind::MacCall(m), .. }]) = f.body.as_ref().map(|b| &b.stmts[..])
            && m.style == MacStmtStyle::Braces
            && matches!(m.mac.args.tokens.get(0), Some(TokenTree::Token(Token { kind: T::Ident(..), .. }, _)))
            && let name = path_to_string(&m.mac.path)
            && (name == "sylvanite_ct::avx2" || name == "sylvanite_ct::avx512" && f.ident.as_str() == "f1600x4")
        {
            self.seen.push(m.mac.path.span.lo());
        }
        visit::walk_fn(self, kind)
    }
    fn visit_mac_call(&mut self, mac: &'a MacCall) {
        match path_to_string(&mac.path).as_str() {
            _ if self.seen.contains(&mac.path.span.lo()) => self.arguments(mac, 2, Delimiter::Brace),
            "matches" => self.matches(mac),
            name if listed(MACROS, name) => self.arguments(mac, 0, Delimiter::Bracket),
            _ => self.refuse(mac.path.span, "this macro is not allowed here"),
        }
    }
    fn visit_path(&mut self, path: &'a Path) {
        self.foreign(path.span, &names(path));
        visit::walk_path(self, path)
    }
    fn visit_param_bound(&mut self, bound: &'a GenericBound, _: BoundKind) {
        if let GenericBound::Trait(t) = bound && listed(COMPARE, &last(&t.trait_ref.path)) {
            self.refuse(t.span, "a bound on Clone, Copy or a comparison is not allowed");
        }
        visit::walk_param_bound(self, bound)
    }
    fn visit_variant(&mut self, v: &'a Variant) {
        if v.disr_expr.as_ref().is_some_and(|d| !matches!(d.value.kind, ExprKind::Lit(_))) {
            self.refuse(v.span, "a discriminant must be a literal, since its value could depend on the target");
        }
        visit::walk_variant(self, v)
    }
    fn visit_field_def(&mut self, f: &'a FieldDef) {
        let before = std::mem::replace(&mut self.in_field, true);
        visit::walk_field_def(self, f);
        self.in_field = before;
    }
    fn visit_ty(&mut self, t: &'a Ty) {
        match &t.kind {
            TyKind::Ptr(_) => self.refuse(t.span, "raw pointers are not allowed"),
            TyKind::Ref(_, MutTy { mutbl: Mutability::Mut, .. }) if self.in_field => self.refuse(t.span, "a field or a type alias cannot hold a &mut"),
            _ => visit::walk_ty(self, t),
        }
    }
    fn visit_expr(&mut self, e: &'a Expr) {
        match &e.kind {
            ExprKind::ConstBlock(_) => self.refuse(e.span, "const blocks are not allowed, since rustc computes them for one target"),
            ExprKind::AddrOf(BorrowKind::Raw, ..) => self.refuse(e.span, "raw pointers are not allowed"),
            ExprKind::Lit(l) if l.kind == LitKind::Float || l.suffix.is_some_and(|s| listed(BANNED, s.as_str())) => self.refuse(e.span, "literals of type float or isize are not allowed"),
            _ => visit::walk_expr(self, e),
        }
    }
}

/// A file is loaded once under its name, so tokens and tree share their places.
fn parser<'a>(sess: &'a ParseSess, file: &str, text: &str) -> Parser<'a> {
    unwrap_or_emit_fatal(new_parser_from_source_str(sess, FileName::Custom(file.into()), text.into(), StripTokens::Nothing))
}

/// The tokens of the file, each with its range in the text.
fn tokens(sess: &ParseSess, file: &str, text: &str) -> Vec<(Token, std::ops::Range<usize>)> {
    let (mut p, mut out) = (parser(sess, file, text), vec![]);
    let at = |x| sess.source_map().lookup_byte_offset(x).pos.0 as usize;
    while p.token != T::Eof {
        out.push((p.token, at(p.token.span.lo())..at(p.token.span.hi())));
        p.bump();
    }
    out
}

fn code(tokens: &[(Token, std::ops::Range<usize>)], text: &str) -> String {
    let mut out: Vec<u8> = text.bytes().map(|b| if b == b'\n' { b } else { b' ' }).collect();
    for (t, range) in tokens {
        for i in range.clone().filter(|&i| text.as_bytes()[i] != b'\n') {
            out[i] = match t.kind {
                T::DocComment(..) => b' ',
                T::Literal(l) if !matches!(l.kind, LitKind::Integer | LitKind::Float) => b'_',
                _ => text.as_bytes()[i],
            };
        }
    }
    String::from_utf8(out).unwrap()
}

fn lint(sess: &ParseSess, models: &str, root: bool, file: &str, text: &str) {
    let tokens = tokens(sess, file, text);
    let krate = parser(sess, file, text).parse_crate_mod().unwrap_or_else(|e| e.emit().raise_fatal());
    let top = krate.spans.inner_span.shrink_to_lo();
    let mut lint = Lint { sess, models, seen: vec![], in_field: false };
    // The first line #[cfg(test)] opens the test module, which ends the file and is not read.
    let (mut items, mut end) = (&krate.items[..], text.len());
    if let Some(at) = text.find(&TESTS[..14]) {
        match items {
            [rest @ .., m] if text[at..].starts_with(TESTS) && tokens.iter().any(|(t, r)| r.start == at + 1 && t.span.lo() == m.span_with_attributes().lo()) => (items, end) = (rest, at),
            _ => lint.refuse(top, "the test module must end the file"),
        }
    }
    krate.attrs.iter().for_each(|a| lint.visit_attribute(a));
    items.iter().for_each(|i| lint.visit_item(i));
    for a in ["#![no_std]", "#![forbid(unsafe_code)]"] {
        if root && !krate.attrs.iter().any(|b| attribute_to_string(b) == a) {
            lint.refuse(top, format!("the crate needs {a}"));
        }
    }
    // Other tools read the files line by line.
    if text.contains("/*") {
        lint.refuse(top, "no block comments, also not in tests");
    }
    let mut before = Token::dummy();
    for pair in tokens.windows(2).take_while(|p| p[0].1.start < end) {
        let (t, next) = (pair[0].0, pair[1].0);
        let names_a_crate = |n: &str| listed("core alloc std", n) && !before.is_keyword(kw::Crate) || n.starts_with("sylvanite_");
        match t.kind {
            T::Pound if !lint.seen.contains(&t.span.lo()) => lint.refuse(t.span, "this attribute is not allowed in a verified crate"),
            T::Ident(_, IdentIsRaw::Yes) | T::Lifetime(_, IdentIsRaw::Yes) => lint.refuse(t.span, "raw names are not allowed"),
            T::Ident(n, _) if listed(BANNED, n.as_str()) || n == kw::Extern && !next.is_keyword(kw::Crate) => lint.refuse(t.span, format!("{n} is not allowed in a verified crate")),
            T::Ident(n, _) if names_a_crate(n.as_str()) && next != T::PathSep => lint.refuse(t.span, "core, alloc, std and sylvanite_* can only name crates, before ::"),
            _ => (),
        }
        before = t;
    }
}

struct Consts;
impl rustc_driver::Callbacks for Consts {
    fn after_analysis(&mut self, _: &rustc_interface::interface::Compiler, tcx: rustc_middle::ty::TyCtxt<'_>) -> rustc_driver::Compilation {
        for d in tcx.hir_body_owners().filter(|&d| tcx.def_kind(d) == rustc_hir::def::DefKind::AnonConst) {
            // None: a const parameter.
            let value = tcx.const_eval_poly(d.into()).ok().map(|v| v.try_to_scalar_int().unwrap().to_bits_unchecked());
            println!("{:?} {value:?}", tcx.def_span(d));
        }
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "consts" {
        return rustc_driver::run_compiler(&args[1..], &mut Consts);
    }
    rustc_span::create_session_globals_then(Edition::Edition2024, &[], None, || {
        let sess = ParseSess::new();
        let first = if args[1] == "lint" { 3 } else { 2 };
        for (i, file) in args[first..].iter().enumerate() {
            let text = std::fs::read_to_string(file).unwrap();
            // rustc rewrites line ends and skips a first line that starts with #!.
            if text.bytes().any(|b| b != b'\n' && !(b' '..=b'~').contains(&b)) || text.starts_with("#!") && !text.starts_with("#![") {
                sess.dcx().fatal(format!("{file}: only printable ASCII, and no #! line"));
            }
            match first {
                3 => lint(&sess, &args[2], i == 0, file, &text),
                _ => print!("{}", code(&tokens(&sess, file, &text), &text)),
            }
        }
        std::process::exit(sess.dcx().has_errors().is_some() as i32)
    })
}
