//! mutgen FILE... -- OTHER...: prints, as JSON lines, each function and constant of the files with its mutants.
//! A mutant replaces the bytes start..end of the file by new text. The other files only supply declarations.

use proc_macro2::Span;
use quote::ToTokens;
use serde_json::{Value, json};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::*;

type Named = Vec<(String, String)>;

/// Names with their types as text: the variants of each enum, the fields of each struct, constants and functions.
#[derive(Default)]
struct Decls {
    enums: Vec<(String, Named)>,
    structs: Vec<Named>,
    consts: Named,
    fns: Named,
}

fn show(t: &impl ToTokens) -> String {
    t.to_token_stream().to_string()
}

impl<'a> Visit<'a> for Decls {
    fn visit_item_mod(&mut self, m: &'a ItemMod) {
        if m.ident != "tests" {
            visit::visit_item_mod(self, m)
        }
    }
    fn visit_item_enum(&mut self, e: &'a ItemEnum) {
        self.enums.push((e.ident.to_string(), e.variants.iter().map(|v| (v.ident.to_string(), show(&v.fields))).collect()))
    }
    fn visit_item_struct(&mut self, s: &'a ItemStruct) {
        self.structs.push(s.fields.iter().filter_map(|f| Some((f.ident.as_ref()?.to_string(), show(&f.ty)))).collect())
    }
    fn visit_item_const(&mut self, c: &'a ItemConst) {
        self.consts.push((c.ident.to_string(), show(&c.ty)))
    }
    fn visit_signature(&mut self, s: &'a Signature) {
        let ins: Vec<String> = s.inputs.iter().map(|a| match a { FnArg::Typed(t) => show(&t.ty), a => show(a) }).collect();
        self.fns.push((s.ident.to_string(), format!("{} {ins:?} {}", show(&s.generics), show(&s.output))))
    }
}

/// The name after x in the list, going round, that has the type of x.
fn next<'b>(list: &'b Named, x: &str) -> Option<&'b String> {
    let i = list.iter().position(|n| n.0 == x)?;
    list[i + 1..].iter().chain(&list[..i]).find(|n| n.1 == list[i].1 && n.0 != x).map(|n| &n.0)
}

fn integer(t: &str) -> bool {
    ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"].contains(&t)
}

struct Muts<'a> {
    decls: &'a Decls,
    here: &'a Decls,
    params: Named,
    pattern: bool,
    lends: bool,
    src: &'a str,
    name: String,
    method: bool,
    out: Vec<Value>,
    own: Vec<Value>,
}

impl Muts<'_> {
    fn text(&self, s: Span) -> &str {
        &self.src[s.byte_range()]
    }
    fn put(&mut self, s: Span, new: &str, op: &str) {
        let r = s.byte_range();
        self.range(r.start, r.end, new, op)
    }
    fn range(&mut self, a: usize, b: usize, new: &str, op: &str) {
        if &self.src[a..b] != new {
            self.out.push(json!({"start": a, "end": b, "new": new, "op": op}));
        }
    }
    fn int(&mut self, l: &LitInt, down: bool) {
        let Ok(n) = l.base10_parse::<u128>() else { return };
        let show = |n: u128| if l.to_string().starts_with("0x") { format!("{n:#x}{}", l.suffix()) } else { format!("{n}{}", l.suffix()) };
        self.put(l.span(), &show(n.wrapping_add(1)), "int");
        if down && n > 0 {
            self.put(l.span(), &show(n - 1), "int");
        }
    }
    /// Replaces a condition, and each part of a chain of && or ||, by a constant.
    fn cond(&mut self, e: &Expr, top: bool) {
        match e {
            Expr::Let(_) => {}
            Expr::Binary(b) if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) => {
                let unit = if matches!(b.op, BinOp::And(_)) { "true" } else { "false" };
                for side in [&b.left, &b.right] {
                    let same = matches!(&**side, Expr::Binary(c) if core::mem::discriminant(&c.op) == core::mem::discriminant(&b.op));
                    if same { self.cond(side, false) } else { self.put(side.span(), unit, "check") }
                }
            }
            _ => {}
        }
        if top && !matches!(e, Expr::Let(_)) {
            self.put(e.span(), "true", "check");
            self.put(e.span(), "false", "check");
        }
    }
    /// Replaces the last name of a path such as E::V by other variants of the same form.
    fn variant(&mut self, p: &Path) {
        let s = &p.segments;
        let (d, n) = (self.decls, s.len());
        if n < 2 {
            return;
        }
        let (e, v) = (s[n - 2].ident.to_string(), s[n - 1].ident.to_string());
        let named = d.enums.iter().any(|x| x.0 == e && next(&x.1, &v).is_some());
        for x in d.enums.iter().filter(|x| if named { x.0 == e } else { x.0.ends_with(&e) || e == "Self" }) {
            if let Some(a) = next(&x.1, &v) {
                self.put(s[n - 1].ident.span(), a, "variant");
            }
        }
    }
    /// The declared types that a parameter, a field or a reference to one may have.
    fn types(&self, e: &Expr) -> Vec<String> {
        let of = |l: &Named, x: &Ident| l.iter().filter(|n| *x == n.0).map(|n| n.1.clone()).collect::<Vec<_>>();
        match e {
            Expr::Path(p) => p.path.get_ident().map_or(vec![], |x| of(&self.params, x)),
            Expr::Field(ExprField { member: Member::Named(x), .. }) => self.decls.structs.iter().flat_map(|l| of(l, x)).collect(),
            Expr::Reference(r) if r.mutability.is_none() => self.types(&r.expr).iter().map(|t| format!("& {t}")).collect(),
            Expr::MethodCall(c) if c.method == "clone" || c.method == "to_vec" => vec!["Vec <".into()],
            _ => vec![],
        }
    }
    /// Other values for an argument of a call or a field of a new struct: the low bit flipped, or an empty list.
    fn value(&mut self, e: &Expr, label: &str) {
        let (t, x) = (self.types(e), self.text(e.span()).to_string());
        if t.iter().any(|t| integer(t)) {
            self.put(e.span(), &format!("{label}({x} ^ 1)"), "value");
        }
        if t.iter().any(|t| t == "bool") {
            self.put(e.span(), &format!("{label}!{x}"), "value");
        }
        if t.iter().any(|t| t.starts_with("& [") && !t.contains(';') || t.starts_with("& Vec <")) {
            // The translator refuses a function that returns a part of a constant.
            let empty = if self.lends { format!("&({x})[..0]") } else { "&[]".into() };
            self.put(e.span(), &format!("{label}{empty}"), "value");
        }
        if t.iter().any(|t| t.starts_with("Vec <")) {
            self.put(e.span(), &format!("{label}alloc::vec::Vec::new()"), "value");
        }
        if t.iter().any(|t| t.starts_with("Option <")) {
            self.put(e.span(), &format!("{label}None"), "value");
        }
    }
    /// Calls another function of the file, or else of the crates, that has the same signature.
    fn callee(&mut self, x: &Ident) {
        let (d, h) = (self.decls, self.here);
        if let Some(a) = next(&h.fns, &x.to_string()).or(next(&d.fns, &x.to_string())).filter(|a| **a != self.name) {
            self.put(x.span(), a, "callee");
        }
    }
    fn swaps(&mut self, args: &punctuated::Punctuated<Expr, Token![,]>) {
        let a: Vec<&Expr> = args.iter().collect();
        a.iter().for_each(|x| self.value(x, ""));
        for w in a.windows(2) {
            let (x, y) = (w[0].span().byte_range(), w[1].span().byte_range());
            let new = format!("{}{}{}", &self.src[y.clone()], &self.src[x.end..y.start], &self.src[x.clone()]);
            self.range(x.start, y.end, &new, "swap");
        }
    }
}

impl<'a> Visit<'a> for Muts<'_> {
    fn visit_attribute(&mut self, _: &'a Attribute) {}
    fn visit_type(&mut self, _: &'a Type) {}
    fn visit_generic_argument(&mut self, _: &'a GenericArgument) {}
    fn visit_expr_binary(&mut self, e: &'a ExprBinary) {
        let op = self.text(e.op.span()).to_string();
        let to: &[&str] = match op.as_str() {
            "+" => &["-", "*"], "-" => &["+"], "*" => &["+", "/"], "/" => &["*", "%"], "%" => &["/", "+"],
            "<<" => &[">>"], ">>" => &["<<"], "&" => &["|", "^"], "|" => &["&", "^"], "^" => &["|", "&"],
            "&&" => &["||"], "||" => &["&&"], "==" => &["!="], "!=" => &["=="],
            "<" => &["<=", "==", ">"], "<=" => &["<", ">"], ">" => &[">=", "==", "<"], ">=" => &[">", "<"],
            "+=" => &["-=", "*=", "="], "-=" => &["+="], "*=" => &["+="], "/=" => &["*="], "%=" => &["/="],
            "<<=" => &[">>="], ">>=" => &["<<="], "&=" => &["|=", "="], "|=" => &["&=", "^=", "="], "^=" => &["|=", "&=", "="],
            _ => &[],
        };
        for t in to {
            self.put(e.op.span(), t, "op");
        }
        visit::visit_expr_binary(self, e)
    }
    fn visit_expr_unary(&mut self, e: &'a ExprUnary) {
        if !matches!(e.op, UnOp::Deref(_)) {
            self.put(e.op.span(), "", "op");
        }
        visit::visit_expr_unary(self, e)
    }
    fn visit_lit(&mut self, l: &'a Lit) {
        match l {
            Lit::Int(i) => self.int(i, true),
            Lit::Bool(b) => self.put(b.span(), if b.value { "false" } else { "true" }, "bool"),
            Lit::Byte(b) => self.put(b.span(), &format!("{}u8", b.value() ^ 1), "int"),
            Lit::ByteStr(b) if !b.value().is_empty() => {
                let mut v = b.value();
                v[0] ^= 1;
                self.put(b.span(), &format!("b\"{}\"", v.escape_ascii()), "int")
            }
            _ => {}
        }
    }
    fn visit_expr_array(&mut self, e: &'a ExprArray) {
        let n = e.elems.len();
        let lit = |x: &Expr| matches!(x, Expr::Lit(_)) || matches!(x, Expr::Unary(u) if matches!(*u.expr, Expr::Lit(_)));
        // A table: its first, middle and last entries.
        if n > 4 && e.elems.iter().all(lit) {
            for i in [0, n / 2, n - 1] {
                let x = match &e.elems[i] { Expr::Unary(u) => &*u.expr, x => x };
                if let Expr::Lit(ExprLit { lit: Lit::Int(l), .. }) = x {
                    self.int(l, false)
                }
            }
        } else {
            visit::visit_expr_array(self, e)
        }
    }
    fn visit_expr_if(&mut self, e: &'a ExprIf) {
        self.cond(&e.cond, true);
        visit::visit_expr_if(self, e)
    }
    fn visit_expr_while(&mut self, e: &'a ExprWhile) {
        self.cond(&e.cond, false);
        self.put(e.cond.span(), "false", "check");
        visit::visit_expr_while(self, e)
    }
    fn visit_block(&mut self, b: &'a Block) {
        for (i, s) in b.stmts.iter().enumerate() {
            match s {
                Stmt::Expr(x, semi) if semi.is_some() || i + 1 < b.stmts.len() => {
                    if !matches!(x, Expr::If(_) | Expr::While(_)) {
                        self.put(s.span(), "", "delete")
                    }
                }
                Stmt::Macro(_) => self.put(s.span(), "", "delete"),
                Stmt::Expr(x @ Expr::Binary(_), None) => self.cond(x, false),
                Stmt::Local(Local { init: Some(x), .. }) => self.cond(&x.expr, false),
                _ => {}
            }
        }
        visit::visit_block(self, b)
    }
    fn visit_expr_method_call(&mut self, e: &'a ExprMethodCall) {
        let m = e.method.to_string();
        let pairs = [("_add", "_sub"), ("_sub", "_add"), ("_mul", "_add"), ("_left", "_right"), ("_right", "_left"), ("_le_", "_be_"),
            ("_shl", "_shr"), ("_shr", "_shl"), ("add", "sub"), ("sub", "add"), ("mul", "add"), ("min", "max"), ("max", "min"),
            ("is_some", "is_none"), ("is_none", "is_some"), ("is_ok", "is_err")];
        for (a, b) in pairs {
            if if a.starts_with('_') { m.contains(a) } else { m == a } {
                self.put(e.method.span(), &m.replace(a, b), "call");
            }
        }
        if m == self.name && self.method && matches!(&*e.receiver, Expr::Path(p) if p.path.is_ident("self")) {
            let r = e.method.span().byte_range();
            self.own.push(json!([r.start, r.end]));
        }
        self.callee(&e.method);
        self.swaps(&e.args);
        visit::visit_expr_method_call(self, e)
    }
    fn visit_expr_call(&mut self, e: &'a ExprCall) {
        if let Expr::Path(p) = &*e.func {
            let last = &p.path.segments.last().unwrap().ident;
            if *last == self.name && if self.method { p.path.segments[0].ident == "Self" } else { p.path.segments.len() == 1 } {
                let r = last.span().byte_range();
                self.own.push(json!([r.start, r.end]));
            } else {
                self.callee(last);
            }
            if p.path.is_ident("Some") {
                self.put(e.span(), "None", "variant");
            }
            // E::V(x) becomes a variant without fields.
            let (d, path) = (self.decls, self.text(p.span()).to_string());
            if let Some((e0, v)) = path.rsplit_once("::") {
                for x in d.enums.iter().filter(|x| x.0.ends_with(e0) && x.1.iter().any(|n| n.0 == v)) {
                    if let Some(a) = x.1.iter().find(|n| n.1.is_empty()) {
                        self.put(e.span(), &format!("{e0}::{}", a.0), "variant");
                    }
                }
            }
        }
        self.swaps(&e.args);
        visit::visit_expr_call(self, e)
    }
    fn visit_expr_path(&mut self, e: &'a ExprPath) {
        let s = &e.path.segments;
        if s.len() == 2 && s[0].ident == "Error" {
            self.put(s[1].ident.span(), if s[1].ident == "Verify" { "Deserialize" } else { "Verify" }, "error");
        }
        self.variant(&e.path);
        if self.pattern {
            return;
        }
        let last = s.last().unwrap().ident.to_string();
        if !last.contains(|c: char| c.is_ascii_lowercase()) {
            let (d, x) = (self.decls, self.text(e.span()).to_string());
            self.put(e.span(), &format!("({x} + 1)"), "const");
            self.put(e.span(), &format!("({x} - 1)"), "const");
            if let Some(a) = next(&d.consts, &last).filter(|_| !d.consts.iter().any(|c| c.0 == last && integer(&c.1))) {
                self.put(s.last().unwrap().ident.span(), a, "const");
            }
        } else if let Some(a) = next(&self.params, &last).filter(|_| s.len() == 1).cloned() {
            self.put(e.span(), &a, "param");
        }
    }
    fn visit_pat(&mut self, p: &'a Pat) {
        let was = core::mem::replace(&mut self.pattern, true);
        if let Pat::TupleStruct(t) = p {
            self.variant(&t.path);
        }
        visit::visit_pat(self, p);
        self.pattern = was;
    }
    fn visit_expr_field(&mut self, e: &'a ExprField) {
        if let Member::Named(x) = &e.member {
            let d = self.decls;
            for a in d.structs.iter().filter_map(|l| next(l, &x.to_string())) {
                self.put(x.span(), a, "field");
            }
        }
        visit::visit_expr_field(self, e)
    }
    fn visit_field_value(&mut self, f: &'a FieldValue) {
        if f.colon_token.is_some() {
            self.value(&f.expr, "");
            return visit::visit_expr(self, &f.expr);
        }
        let x = self.text(f.span()).to_string();
        self.value(&f.expr, &format!("{x}: "));
        if let Some(a) = next(&self.params, &x).cloned() {
            self.put(f.span(), &format!("{x}: {a}"), "param");
        }
    }
    /// An arm is removed if a later last arm is `_`. Its body is replaced by those of its neighbours and of the last arm.
    fn visit_expr_match(&mut self, e: &'a ExprMatch) {
        let n = e.arms.len();
        for (i, a) in e.arms.iter().enumerate() {
            if matches!(e.arms[n - 1].pat, Pat::Wild(_)) && i + 1 < n {
                self.put(a.span(), "", "arm");
            }
            let mut to = vec![(i + 1) % n, (i + n - 1) % n, n - 1];
            to.sort();
            to.dedup();
            for j in to {
                let (x, y) = (self.text(a.body.span()), self.text(e.arms[j].body.span()));
                if x != y {
                    self.put(a.body.span(), &format!("{{ {y} }}"), "arm");
                }
            }
            if let Some((_, g)) = &a.guard {
                self.cond(g, true);
            }
        }
        visit::visit_expr_match(self, e)
    }
    fn visit_expr_cast(&mut self, e: &'a ExprCast) {
        let t = self.text(e.ty.span()).to_string();
        if !matches!(*e.expr, Expr::Lit(_)) && t != "u8" && t != "i8" {
            let narrow = if t.starts_with('i') { "i8" } else { "u8" };
            self.put(e.as_token.span(), &format!("as {narrow} as"), "cast");
        }
        visit::visit_expr_cast(self, e)
    }
    fn visit_macro(&mut self, m: &'a Macro) {
        // vec![x; n], assert!(c) and the like.
        if let Ok(a) = m.parse_body_with(punctuated::Punctuated::<Expr, Token![,]>::parse_terminated) {
            a.iter().for_each(|x| Muts::visit_expr(self, x));
        } else if let Ok(r) = parse2::<ExprRepeat>(proc_macro2::Group::new(proc_macro2::Delimiter::Bracket, m.tokens.clone()).to_token_stream()) {
            Muts::visit_expr(self, &r.expr);
            Muts::visit_expr(self, &r.len);
        } else if let Ok(stmts) = m.parse_body_with(|p: parse::ParseStream| {
            // avx2! { a => statements }
            p.parse::<proc_macro2::TokenTree>()?;
            p.parse::<Token![=>]>()?;
            Block::parse_within(p)
        }) {
            Muts::visit_block(self, &Block { brace_token: Default::default(), stmts });
        }
    }
}

fn function(d: [&Decls; 2], src: &str, file: &str, whole: Span, sig: &Signature, body: &Block, owner: Option<&ItemImpl>) {
    let params = sig.inputs.iter().filter_map(|a| match a {
        FnArg::Typed(PatType { pat, ty, .. }) => match &**pat { Pat::Ident(i) => Some((i.ident.to_string(), show(ty))), _ => None },
        _ => None,
    }).collect();
    let mut m = Muts { decls: d[0], here: d[1], params, pattern: false, lends: show(&sig.output).contains('&'), src, name: sig.ident.to_string(), method: owner.is_some(), out: vec![], own: vec![] };
    m.visit_block(body);
    let args: Vec<String> = sig.inputs.iter().map(|a| match a {
        FnArg::Receiver(_) => "self".into(),
        FnArg::Typed(t) => match &*t.pat { Pat::Ident(i) => i.ident.to_string(), _ => "?".into() },
    }).collect();
    let generics: Vec<String> = sig.generics.params.iter().filter_map(|g| match g {
        GenericParam::Type(t) => Some(t.ident.to_string()),
        GenericParam::Const(c) => Some(c.ident.to_string()),
        _ => None,
    }).collect();
    let r = |s: Span| [s.byte_range().start, s.byte_range().end];
    let imp = owner.map(|i| json!({"header": format!("impl{} {} {}", i.generics.to_token_stream(), i.self_ty.to_token_stream(), i.generics.where_clause.to_token_stream()),
        "ty": i.self_ty.to_token_stream().to_string().split(' ').next(), "end": r(i.span())[1]}));
    println!("{}", json!({"file": file, "kind": "fn", "name": m.name, "span": r(whole), "sig": r(sig.span()), "ident": r(sig.ident.span()),
        "body": r(body.span()), "args": args, "generics": generics, "const": sig.constness.is_some(), "impl": imp, "own": m.own, "mutants": m.out}));
}

fn constant(d: [&Decls; 2], src: &str, file: &str, whole: Span, id: &Ident, e: &Expr, owner: Option<&ItemImpl>) {
    let mut m = Muts { decls: d[0], here: d[1], params: vec![], pattern: false, lends: false, src, name: id.to_string(), method: false, out: vec![], own: vec![] };
    m.visit_expr(e);
    let r = |s: Span| [s.byte_range().start, s.byte_range().end];
    let imp = owner.map(|i| json!({"header": format!("impl{} {}", i.generics.to_token_stream(), i.self_ty.to_token_stream()),
        "ty": i.self_ty.to_token_stream().to_string().split(' ').next(), "end": r(i.span())[1]}));
    println!("{}", json!({"file": file, "kind": "const", "name": m.name, "span": r(whole), "ident": r(id.span()), "impl": imp, "own": [], "mutants": m.out}));
}

fn items(d: [&Decls; 2], src: &str, file: &str, list: &[Item]) {
    for item in list {
        match item {
            Item::Fn(f) => function(d, src, file, f.span(), &f.sig, &f.block, None),
            Item::Const(c) => constant(d, src, file, c.span(), &c.ident, &c.expr, None),
            Item::Impl(i) => for x in &i.items {
                match x {
                    ImplItem::Fn(f) => function(d, src, file, f.span(), &f.sig, &f.block, Some(i)),
                    ImplItem::Const(c) => constant(d, src, file, c.span(), &c.ident, &c.expr, Some(i)),
                    _ => {}
                }
            },
            Item::Trait(t) if t.items.iter().any(|x| matches!(x, TraitItem::Fn(f) if f.default.is_some())) => {
                eprintln!("mutgen: {file}: provided methods of {} are not mutated", t.ident)
            }
            Item::Macro(m) => eprintln!("mutgen: {file}: macro {} is not mutated", m.mac.path.to_token_stream()),
            Item::Mod(m) if m.ident != "tests" => if let Some((_, l)) = &m.content { items(d, src, file, l) },
            _ => {}
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let read = |f: &String| std::fs::read_to_string(f).unwrap();
    let mut all = Decls::default();
    args.iter().filter(|f| *f != "--").for_each(|f| all.visit_file(&parse_file(&read(f)).unwrap()));
    for file in args.iter().take_while(|f| *f != "--") {
        let src = read(file);
        let (ast, mut here) = (parse_file(&src).unwrap(), Decls::default());
        here.visit_file(&ast);
        items([&all, &here], &src, file, &ast.items);
    }
}
