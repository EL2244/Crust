//! thir RUSTC-ARGS: type-checks and borrow-checks a crate, then prints its types, traits and bodies (rustc's THIR) as JSON.
//! It decides nothing about meaning: second.py does. Types, patterns and expressions that it does not know are printed as
//! {"k":"unsupported"}. Bounds other than trait bounds are left out, and so are items other than functions, constants, structs, enums,
//! traits and their impls.
#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_ast::LitKind;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::mir::BorrowKind;
use rustc_middle::thir::*;
use rustc_middle::ty::{self, GenericArgsRef, Ty, TyCtxt, TypingEnv};

fn q(s: impl AsRef<str>) -> String {
    let mut o = String::from("\"");
    for c in s.as_ref().chars() {
        match c {
            '"' | '\\' => o.extend(['\\', c]),
            c if c < ' ' => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o + "\""
}
fn list(v: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", v.into_iter().collect::<Vec<_>>().join(","))
}
fn opt(v: Option<String>) -> String {
    v.unwrap_or("null".into())
}
macro_rules! obj {
    ($($k:ident: $v:expr),*) => { format!("{{{}}}", [$(format!("\"{}\":{}", stringify!($k), $v)),*].join(",")) };
}

struct Cx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    thir: Option<&'a Thir<'tcx>>,
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Crate name and path components; an impl block prints as {impl}.
    fn path(&self, d: DefId) -> String {
        let p = self.tcx.def_path(d);
        let parts = p.data.iter().map(|x| x.data.get_opt_name().map_or("{impl}".into(), |n| n.to_string()));
        list(std::iter::once(self.tcx.crate_name(d.krate).to_string()).chain(parts).map(q))
    }
    /// An item, with the type and trait of the impl block or the trait that holds it.
    fn item(&self, d: DefId) -> String {
        let t = self.tcx;
        let parent = t.opt_parent(d);
        let imp = parent.filter(|&p| matches!(t.def_kind(p), DefKind::Impl { .. }));
        let tr = parent.filter(|&p| t.def_kind(p) == DefKind::Trait);
        let c = Cx { tcx: t, env: TypingEnv::post_analysis(t, imp.unwrap_or(d)), thir: None };
        obj!(path: self.path(d),
            impl_ty: opt(imp.map(|i| c.ty(t.type_of(i).instantiate_identity().skip_norm_wip()))),
            impl_trait: opt(imp.and_then(|i| t.impl_opt_trait_ref(i)).map(|r| c.trait_ref(r.instantiate_identity().skip_norm_wip()))),
            in_trait: opt(tr.map(|d| self.path(d))))
    }
    fn trait_ref(&self, r: ty::TraitRef<'tcx>) -> String {
        obj!(path: self.path(r.def_id), args: self.args(r.args))
    }
    fn cst(&self, c: ty::Const<'tcx>) -> String {
        let c = self.tcx.normalize_erasing_regions(self.env, ty::Unnormalized::new_wip(c));
        match c.kind() {
            ty::ConstKind::Param(p) => obj!(k: q("param"), name: q(p.name.as_str())),
            ty::ConstKind::Value(v) => self.value(v),
            _ => obj!(k: q("unsupported"), what: q(format!("{c:?}"))),
        }
    }
    fn value(&self, v: ty::Value<'tcx>) -> String {
        match (v.valtree.try_to_leaf(), v.ty.kind()) {
            (Some(s), ty::Int(_)) => obj!(k: q("lit"), ty: self.ty(v.ty), v: s.to_int(s.size())),
            (Some(s), ty::Uint(_) | ty::Bool) => obj!(k: q("lit"), ty: self.ty(v.ty), v: s.to_uint(s.size())),
            _ => obj!(k: q("unsupported"), what: q(format!("{v:?}"))),
        }
    }
    fn args(&self, a: GenericArgsRef<'tcx>) -> String {
        list(a.iter().filter_map(|x| x.as_type().map(|t| self.ty(t)).or(x.as_const().map(|c| obj!(k: q("const"), c: self.cst(c))))))
    }
    fn ty(&self, t: Ty<'tcx>) -> String {
        let t = self.tcx.normalize_erasing_regions(self.env, ty::Unnormalized::new_wip(t));
        match *t.kind() {
            ty::Bool | ty::Int(_) | ty::Uint(_) | ty::Never | ty::Str => obj!(k: q(t.to_string())),
            ty::Ref(_, t, m) => obj!(k: q(if m.is_mut() { "mut" } else { "ref" }), t: self.ty(t)),
            ty::Slice(t) => obj!(k: q("slice"), t: self.ty(t)),
            ty::Array(t, n) => obj!(k: q("array"), t: self.ty(t), n: self.cst(n)),
            ty::Tuple(ts) => obj!(k: q("tuple"), ts: list(ts.iter().map(|t| self.ty(t)))),
            ty::Adt(d, a) => obj!(k: q("adt"), path: self.path(d.did()), args: self.args(a)),
            ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) =>
                obj!(k: q("assoc"), name: q(self.tcx.item_name(def_id).as_str()), of: obj!(path: self.path(self.tcx.parent(def_id)), args: self.args(args))),
            ty::Param(p) => obj!(k: q("param"), name: q(p.name.as_str())),
            _ => obj!(k: q("unsupported"), what: q(format!("{t:?}"))),
        }
    }
    /// Type and const parameters in order, and the trait bounds other than Sized.
    fn generics(&self, d: DefId) -> String {
        let t = self.tcx;
        let g = t.generics_of(d);
        let ps = (0..g.count()).map(|i| g.param_at(i, t)).filter_map(|p| match p.kind {
            ty::GenericParamDefKind::Lifetime => None,
            ty::GenericParamDefKind::Type { .. } => Some(obj!(k: q("type"), name: q(p.name.as_str()))),
            ty::GenericParamDefKind::Const { .. } => Some(obj!(k: q("const"), name: q(p.name.as_str()),
                ty: self.ty(t.type_of(p.def_id).instantiate_identity().skip_norm_wip()))),
        });
        let bounds = t.clauses_of(d).instantiate_identity(t).clauses.into_iter().filter_map(|c| {
            let c = c.skip_norm_wip().as_trait_clause()?.skip_binder().trait_ref;
            let l = t.lang_items();
            (![l.sized_trait(), l.meta_sized_trait(), l.pointee_sized_trait()].contains(&Some(c.def_id))).then(|| self.trait_ref(c))
        });
        obj!(params: list(ps), bounds: list(bounds))
    }
    /// The trait bounds of d other than Sized, at these arguments.
    fn bounds_at(&self, d: DefId, a: GenericArgsRef<'tcx>) -> String {
        let t = self.tcx;
        list(t.clauses_of(d).instantiate(t, a).clauses.into_iter().filter_map(|c| {
            let c = c.skip_norm_wip().as_trait_clause()?.skip_binder().trait_ref;
            let l = t.lang_items();
            (![l.sized_trait(), l.meta_sized_trait(), l.pointee_sized_trait()].contains(&Some(c.def_id))).then(|| self.trait_ref(c))
        }))
    }
    fn callee(&self, d: DefId, a: GenericArgsRef<'tcx>) -> String {
        let a = self.tcx.normalize_erasing_regions(self.env, ty::Unnormalized::new_wip(a));
        let r = match ty::Instance::try_resolve(self.tcx, self.env, d, a) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), args })) => Some((d, args)),
            _ => None,
        };
        let sig = self.tcx.liberate_late_bound_regions(d, self.tcx.fn_sig(d).instantiate_identity().skip_norm_wip());
        let c = Cx { tcx: self.tcx, env: TypingEnv::post_analysis(self.tcx, d), thir: None };
        obj!(item: self.item(d), args: self.args(a), provided: self.tcx.trait_of_assoc(d).is_some() && self.tcx.defaultness(d).has_value(), formals: list(sig.inputs().iter().map(|&t| c.ty(t))),
            resolved: opt(r.map(|(d, a)| obj!(item: self.item(d), args: self.args(a), bounds: self.bounds_at(d, a)))))
    }
    fn adt_names(&self, d: ty::AdtDef<'tcx>, v: rustc_abi::VariantIdx) -> String {
        let x = d.variant(v);
        obj!(path: self.path(d.did()), is_enum: d.is_enum(), variant: q(x.name.as_str()), index: v.as_u32(),
            variants: list(d.variants().iter().map(|v| q(v.name.as_str()))),
            arity: list(d.variants().iter().map(|v| v.fields.len().to_string())),
            fields: list(x.fields.iter().map(|f| q(f.name.as_str()))))
    }
    fn pat(&self, p: &Pat<'tcx>) -> String {
        let subs = |s: &[FieldPat<'tcx>]| list(s.iter().map(|f| obj!(field: f.field.as_u32(), pat: self.pat(&f.pattern))));
        let k = match &p.kind {
            PatKind::Wild => obj!(k: q("wild")),
            PatKind::Binding { name, mode, var, subpattern: None, .. } => obj!(k: q("bind"), name: q(name.as_str()), id: var.0.local_id.as_u32(),
                by: q(match mode.0 { rustc_hir::ByRef::No => "value", rustc_hir::ByRef::Yes(_, m) if m.is_mut() => "mut", _ => "ref" })),
            PatKind::Variant { adt_def, variant_index, subpatterns, .. } =>
                obj!(k: q("variant"), adt: self.adt_names(*adt_def, *variant_index), subs: subs(subpatterns)),
            PatKind::Leaf { subpatterns } => obj!(k: q("leaf"), subs: subs(subpatterns),
                adt: opt(p.ty.ty_adt_def().map(|d| self.adt_names(d, rustc_abi::FIRST_VARIANT)))),
            PatKind::Deref { subpattern, .. } => obj!(k: q("deref"), pat: self.pat(subpattern)),
            PatKind::Constant { value } => obj!(k: q("const"), c: self.value(*value)),
            PatKind::Or { pats } => obj!(k: q("or"), pats: list(pats.iter().map(|p| self.pat(p)))),
            k => obj!(k: q("unsupported"), what: q(format!("{k:?}"))),
        };
        obj!(ty: self.ty(p.ty), p: k)
    }
    fn block(&self, b: BlockId) -> String {
        let t = self.thir.unwrap();
        let b = &t[b];
        let stmts = b.stmts.iter().map(|&s| match &t[s].kind {
            StmtKind::Expr { expr, .. } => obj!(k: q("expr"), e: self.expr(*expr)),
            StmtKind::Let { pattern, initializer, else_block, .. } => obj!(k: q("let"), pat: self.pat(pattern),
                init: opt(initializer.map(|e| self.expr(e))), els: opt(else_block.map(|b| self.block(b)))),
        });
        obj!(k: q(if b.targeted_by_break { "unsupported" } else { "block" }), stmts: list(stmts), e: opt(b.expr.map(|e| self.expr(e))))
    }
    fn expr(&self, id: ExprId) -> String {
        let t = self.thir.unwrap();
        let e = &t[id];
        let x = |e: &ExprId| self.expr(*e);
        let xs = |v: &[ExprId]| list(v.iter().map(x));
        let k = match &e.kind {
            ExprKind::Scope { value, region_scope, .. } if matches!(t[*value].kind, ExprKind::Loop { .. }) => {
                let ExprKind::Loop { body } = &t[*value].kind else { unreachable!() };
                obj!(k: q("loop"), label: q(format!("{region_scope:?}")), body: x(body))
            }
            ExprKind::Scope { value: s, .. } | ExprKind::Use { source: s } | ExprKind::NeverToAny { source: s }
            | ExprKind::PlaceTypeAscription { source: s, .. } | ExprKind::ValueTypeAscription { source: s, .. } => return x(s),
            ExprKind::If { cond, then, else_opt, .. } => obj!(k: q("if"), c: x(cond), a: x(then), b: opt(else_opt.as_ref().map(x))),
            ExprKind::Call { ty, args, .. } => match *ty.kind() {
                ty::FnDef(d, a) => obj!(k: q("call"), f: self.callee(d, self.tcx.instantiate_bound_regions_with_erased(a)), args: xs(args)),
                _ => obj!(k: q("unsupported"), what: q("indirect call")),
            },
            ExprKind::Deref { arg } => obj!(k: q("deref"), e: x(arg)),
            ExprKind::Binary { op, lhs, rhs } => obj!(k: q("binary"), op: q(format!("{op:?}")), a: x(lhs), b: x(rhs)),
            ExprKind::LogicalOp { op, lhs, rhs } => obj!(k: q("logic"), op: q(format!("{op:?}")), a: x(lhs), b: x(rhs)),
            ExprKind::Unary { op, arg } => obj!(k: q("unary"), op: q(format!("{op:?}")), e: x(arg)),
            ExprKind::Cast { source } => obj!(k: q("cast"), e: x(source)),
            ExprKind::PointerCoercion { cast, source, .. } => obj!(k: q("coerce"), how: q(format!("{cast:?}")), e: x(source)),
            ExprKind::Let { expr, pat } => obj!(k: q("iflet"), e: x(expr), pat: self.pat(pat)),
            ExprKind::Match { scrutinee, arms, .. } => obj!(k: q("match"), e: x(scrutinee), arms: list(arms.iter().map(|&a|
                obj!(pat: self.pat(&t[a].pattern), guard: opt(t[a].guard.as_ref().map(x)), body: x(&t[a].body))))),
            ExprKind::Block { block } => self.block(*block),
            ExprKind::Assign { lhs, rhs } => obj!(k: q("assign"), a: x(lhs), b: x(rhs)),
            ExprKind::AssignOp { op, lhs, rhs } => obj!(k: q("assignop"), op: q(format!("{op:?}")), a: x(lhs), b: x(rhs)),
            ExprKind::Field { lhs, name, variant_index } => obj!(k: q("field"), e: x(lhs), index: name.as_u32(),
                adt: opt(t[*lhs].ty.ty_adt_def().map(|d| self.adt_names(d, *variant_index)))),
            ExprKind::Index { lhs, index } => obj!(k: q("index"), e: x(lhs), i: x(index)),
            ExprKind::VarRef { id } => obj!(k: q("var"), id: id.0.local_id.as_u32()),
            ExprKind::Borrow { borrow_kind, arg } => obj!(k: q(match borrow_kind {
                BorrowKind::Shared => "borrow", BorrowKind::Mut { .. } => "borrowmut", _ => "unsupported" }), e: x(arg)),
            ExprKind::Break { label, value: None } => obj!(k: q("break"), label: q(format!("{label:?}"))),
            ExprKind::Continue { label } => obj!(k: q("continue"), label: q(format!("{label:?}"))),
            ExprKind::Return { value } => obj!(k: q("return"), e: opt(value.as_ref().map(x))),
            ExprKind::Repeat { value, count } => obj!(k: q("repeat"), e: x(value), n: self.cst(*count)),
            ExprKind::Array { fields } => obj!(k: q("array"), es: xs(fields)),
            ExprKind::Tuple { fields } => obj!(k: q("tuple"), es: xs(fields)),
            ExprKind::Adt(a) => obj!(k: q("adt"), adt: self.adt_names(a.adt_def, a.variant_index),
                fields: list(a.fields.iter().map(|f| obj!(index: f.name.as_u32(), e: x(&f.expr)))),
                base: match &a.base { AdtExprBase::None => "null".into(), AdtExprBase::Base(b) => x(&b.base),
                    _ => obj!(ty: "null", e: obj!(k: q("unsupported"))) }),
            ExprKind::Literal { lit, neg } => match lit.node {
                LitKind::Int(n, _) => obj!(k: q("lit"), v: format!("{}{}", if *neg { "-" } else { "" }, n.get())),
                LitKind::Byte(n) => obj!(k: q("lit"), v: n),
                LitKind::Bool(b) => obj!(k: q("lit"), v: b as u8),
                LitKind::ByteStr(s, _) => obj!(k: q("bytes"), v: list(s.as_byte_str().iter().map(|b| b.to_string()))),
                LitKind::Str(s, _) => obj!(k: q("str"), v: q(s.as_str())),
                k => obj!(k: q("unsupported"), what: q(format!("{k:?}"))),
            },
            ExprKind::NamedConst { def_id, args, .. } => obj!(k: q("named"), item: self.item(*def_id), args: self.args(args)),
            ExprKind::ConstParam { param, .. } => obj!(k: q("param"), name: q(param.name.as_str())),
            k => obj!(k: q("unsupported"), what: q(format!("{k:?}").split([' ', '(']).next().unwrap())),
        };
        obj!(ty: self.ty(e.ty), e: k)
    }
}

struct Dump;
impl rustc_driver::Callbacks for Dump {
    fn after_analysis<'tcx>(&mut self, _: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> rustc_driver::Compilation {
        let (mut bodies, mut adts, mut traits, mut impls) = (vec![], vec![], vec![], vec![]);
        for d in tcx.hir_crate_items(()).definitions() {
            let (id, kind) = (d.to_def_id(), tcx.def_kind(d));
            if matches!(kind, DefKind::Mod | DefKind::Use | DefKind::ExternCrate | DefKind::Macro(_)) { continue }
            let cx = Cx { tcx, env: TypingEnv::post_analysis(tcx, id), thir: None };
            let file = tcx.sess.source_map().span_to_filename(tcx.def_span(id).source_callsite());
            let file = q(file.prefer_local_unconditionally().to_string());
            match kind {
                DefKind::Fn | DefKind::AssocFn | DefKind::Const { .. } | DefKind::AssocConst { .. } if tcx.hir_maybe_body_owned_by(d).is_some() => {
                    let (thir, root) = tcx.thir_body(d).unwrap();
                    let thir = thir.borrow();
                    let cx = Cx { thir: Some(&thir), ..cx };
                    let (is_fn, ret) = match thir.body_type { BodyTy::Fn(s) => (true, s.output()), BodyTy::Const(t) | BodyTy::GlobalAsm(t) => (false, t) };
                    bodies.push(obj!(item: cx.item(id), file: file, is_fn: is_fn, generics: cx.generics(id), ret: cx.ty(ret),
                        params: list(thir.params.iter().map(|p| cx.pat(p.pat.as_ref().unwrap()))), body: cx.expr(root)));
                }
                DefKind::Struct | DefKind::Enum => {
                    let a = tcx.adt_def(id);
                    adts.push(obj!(path: cx.path(id), file: file, is_enum: a.is_enum(), generics: cx.generics(id), variants: list(a.variants().iter_enumerated().map(|(i, v)|
                        obj!(name: q(v.name.as_str()), discr: if a.is_enum() { a.discriminant_for_variant(tcx, i).to_string() } else { "0".into() }, fields: list(v.fields.iter().map(|f|
                            obj!(name: q(f.name.as_str()), ty: cx.ty(tcx.type_of(f.did).instantiate_identity().skip_norm_wip())))))))));
                }
                DefKind::Trait => traits.push(obj!(path: cx.path(id), file: file, types: list(tcx.associated_item_def_ids(id).iter()
                    .filter(|&&i| tcx.def_kind(i) == DefKind::AssocTy).map(|&i| q(tcx.item_name(i).as_str()))))),
                DefKind::Impl { of_trait: true } => impls.push(obj!(file: file, generics: cx.generics(id),
                    ty: cx.ty(tcx.type_of(id).instantiate_identity().skip_norm_wip()),
                    tr: cx.trait_ref(tcx.impl_trait_ref(id).instantiate_identity().skip_norm_wip()),
                    items: list(tcx.associated_item_def_ids(id).iter().filter(|&&i| tcx.def_kind(i) != DefKind::AssocTy).map(|&i| cx.item(i))))),
                _ => {}
            }
        }
        println!("{}", obj!(name: q(tcx.crate_name(LOCAL_CRATE).as_str()), bodies: list(bodies), adts: list(adts), traits: list(traits), impls: list(impls)));
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    args.push("-Zno-steal-thir".into());
    rustc_driver::run_compiler(&args, &mut Dump);
}
