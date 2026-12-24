//! Circuits for X (relation Cleared, checked in the aggregation node) and U. No adder is used. Witness words can be replaced by name (base::hint) for attacks.
use crate::trie::*; use base::{*, A::{N, W}}; use prover::{circuit::*, field::*, hash::LF};
thread_local!(pub static ATK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
fn ov(name: &str, i: usize, v: &mut [u64]) { if ATK.get() { let h = hint(&format!("{name}{i}"), v); v.copy_from_slice(&h); } }
fn pk(w: &[Kv]) -> Fv { if w.len() == 3 { Fv::pack(w) } else if w.len() == 1 { w[0].f().clone() } else { Fv::pack(&[w[0].clone(), w[1].clone(), Kv::default()]) } }
/// fresh bits, three to a row: (b0 + b1 y + b2 y^2)^2 = b0 + b1 y^2 + b2 y^4
fn bitv(c: &mut Cx, name: &'static str, v: &[u64]) -> Vec<Kv> { let b: Vec<Kv> = v.iter().map(|x| c.word(*x)).collect(); let y = [F::ONE, F::Y2, F::Y2 * F::Y2];
    chk(c, name, |c| for g in b.chunks(3) { let p = pk(g); let mut s = Fv::default(); for (x, e) in g.iter().zip(y) { s.acc(&x.f().scale(e)); } c.enforce(&p, &p, &s); }); b }
/// the top n bits (whole words), top first
fn top(c: &mut Cx, id: usize, k: &[Kv], n: usize) -> Vec<Kv> { let mut o = vec![]; for j in 0..(n + 63) / 64 { let w = &k[3 - j]; let mut v: Vec<u64> = (0..64).map(|i| w.v() >> (63 - i) & 1).collect(); ov("bits", 4 * id + j, &mut v);
    let b = bitv(c, "q.bit", &v); chk(c, "q.sum", |c| { let mut s = Kv::default(); for (i, x) in b.iter().enumerate() { s.acc(&x.scale(1 << (63 - i))); } c.eqk(&s, w) }); o.extend(b); } o }
fn lin(c: &Cx, k: u64, t: &[(&Kv, u64)]) -> Kv { let mut s = c.ck(k); for (x, a) in t { s.acc(&x.scale(*a)); } s }
/// selectors of the slot in the part call (e) and in the top call (f), and both tweaks
struct Rt { e: Kv, f: Kv, t: [Kv; 2] }
fn route(c: &mut Cx, tw: &Tw, l: usize, b: &[Kv]) -> Rt { let (b2, b1, b0) = (&b[0], &b[1], &b[2]); let p = c.mulk(b1, b2); let f1 = c.mulk(b0, &b1.xor(&p)).xor(b2).xor(&p); let l1 = lin(c, 15, &[(b1, 60), (b2, 51), (&p, 15)]);
    let e = c.mulk(b0, &l1).xor(&lin(c, 3, &[(b1, 51), (b2, 15), (&p, 60)])); Rt { e, f: lin(c, 3, &[(&f1, 15), (&p, 51)]), t: [lin(c, tw.t(0, l), &[(&f1, tw.part), (&p, 2 * tw.part)]), c.ck(tw.t(3, l))] } }
fn node(c: &mut Cx, nm: &str, i: usize, t: &Kv, cur: &Dv, e: &Kv, s: &[Dg]) -> ([Kv; 12], Dv) { let p = match e.v() { 12 => 1, 48 => 2, _ => 0 }; let mut v: [u64; 12] = std::array::from_fn(|i| if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] });
    ov(nm, i, &mut v); let lf = c.ck(LF); c.compress(t, &lf, &v.map(In::New), Some((cur, e.clone()))) }
fn xor(a: &[Kv], b: &[Kv]) -> Vec<Kv> { a.iter().zip(b).map(|(x, y)| x.xor(y)).collect() }
/// r = 1 forces d != 0
fn nz(c: &mut Cx, d: &[Kv], r: &Kv) { let p = Fv::pack(d); let (i, j) = if r.v() == 0 { (F::ZERO, 0) } else if p.v.is_zero() { (F::ZERO, kinv(d[3].v())) } else { (p.v.inv(), 0) }; let (i, j) = (c.elem(i), c.word(j)); c.dot_is(&[(&p, &i), (d[3].f(), j.f())], r.f()); }
fn leaf(c: &mut Cx, tw: &Tw, k: &[u64]) -> ([Kv; 12], Dv) { let t = c.ck(tw.leaf); c.h(&t, &std::array::from_fn(|i| In::New(k[i]))) }
fn mono(c: &mut Cx, n: &'static str, b: &[Kv]) { chk(c, n, |c| for w in b.windows(2) { let x = not(c, &w[0]); c.enforce(w[1].f(), x.f(), &Fv::default()); }) }
/// The root reached from a leaf without nf, depth at most d: 2d + 1 calls.
pub fn x_in(c: &mut Cx, tw: &Tw, cc: usize, d: usize, nf: &[Kv], p: &QPath) -> Dv { let b = top(c, 0, nf, 3 * (cc + d)); let (k, mut cur) = leaf(c, tw, &p.leaf.concat()); let one = c.ck(1);
    chk(c, "x.neq", |c| for j in 0..3 { nz(c, &xor(&k[4 * j..4 * j + 4], nf), &one); });
    let mut v: Vec<u64> = (0..d).map(|l| (l < p.sib.len()) as u64).collect(); ov("on", 0, &mut v); let on = bitv(c, "x.on.bit", &v); mono(c, "x.mono", &on);
    for l in (0..d).rev() { let r = route(c, tw, cc + l, &b[3 * (cc + l)..]); let s = p.sib.get(l).unwrap_or(&[Z; 4]); let a = node(c, "xa", l, &r.t[0], &cur, &r.e, &s[..2]).1; let o = node(c, "xb", l, &r.t[1], &a, &r.f, &s[2..]).1; cur = seld(c, &on[l], &cur, &o); } cur }
/// Witness of the Cleared check; rt = 0 leaves that nf unchecked.
#[derive(Clone, Default, PartialEq, Debug)] pub struct Cleared { pub nf: [Dg; 2], pub rt: [Dg; 2], pub p: [QPath; 2] }
impl Cleared { pub fn digest(&self, c: usize, d: &Dg) -> Dg { hcl(c, d, &self.nf, &self.rt) } }
/// d, or d' = H_cl(d, nf_0, rt_0, nf_1, rt_1): 4 dp + 5 calls
pub fn cleared_in(c: &mut Cx, cc: usize, dp: usize, d: &Dv, w: Option<&Cleared>) -> Dv { let (tw, e) = (Tw::new(), Cleared::default()); let x = w.unwrap_or(&e); let (m, h) = hk_in(c, "cl", &[W(d), N(&x.nf[0]), N(&x.rt[0]), N(&x.nf[1]), N(&x.rt[1])]);
    let mut v = [w.is_some() as u64, (x.rt[0] != Z) as u64, (x.rt[1] != Z) as u64]; ov("clr", 0, &mut v); let g = bitv(c, "x.cleared.bit", &v);
    for j in 0..2 { let (nf, rt) = (&m[4 + 8 * j..8 + 8 * j], &m[8 + 8 * j..12 + 8 * j]); let dm = QPath { sib: vec![], leaf: [x.nf[j].map(|w| !w); 3] }; let r = x_in(c, &tw, cc, dp, nf, if v[1 + j] == 1 { &x.p[j] } else { &dm });
        chk(c, "x.root", |c| eq_if(c, &g[1 + j], &r, rt)); chk(c, "x.skip", |c| { let n = not(c, &g[1 + j]); eq_if(c, &n, rt, &Dv::default()) }); } seld(c, &g[0], d, &h) }
fn mixv(t: &[(&Kv, &[Kv])]) -> Dg { std::array::from_fn(|i| t.iter().fold(0, |s, x| s ^ kmul(x.0.v(), x.1[i].v()))) }
/// out = sum of coefficient * words
fn mix(c: &mut Cx, t: &[(&Kv, &[Kv])], out: &[Kv]) { for i in (0..out.len()).step_by(3) { let e = out.len().min(i + 3); let p: Vec<Fv> = t.iter().map(|x| pk(&x.1[i..e])).collect(); c.dot_is(&t.iter().zip(&p).map(|(x, p)| (x.0.f(), p)).collect::<Vec<_>>(), &pk(&out[i..e])); } }
/// One insertion: old depth and split level at most d. 4d + 9 calls.
pub fn u_in(c: &mut Cx, tw: &Tw, cc: usize, d: usize, rt: &[Kv], nf: &[Kv], p: &QPath) -> Dv { let nl = (d + 1).min(LEVELS - cc); let nb = 3 * (cc + nl); let (one, zr, zd) = (c.ck(1), Kv::default(), c.cd(&tw.z));
    let (kw, lf) = leaf(c, tw, &p.leaf.concat()); let k = [&kw[..4], &kw[4..8], &kw[8..], nf]; let x: Vec<Vec<Kv>> = (0..3).map(|j| xor(k[j], nf)).collect(); chk(c, "u.neq", |c| for j in 0..3 { nz(c, &x[j], &one); });
    let mut v = p.leaf.map(|k| (k == Z) as u64); ov("z", 0, &mut v); let z = v.map(|v| c.word(v)); chk(c, "u.free", |c| for j in 0..3 { eq_if(c, &z[j], k[j], &Dv::default()); }); chk(c, "u.used", |c| for j in 0..3 { nz(c, k[j], &z[j].xor(&one)); }); let sp = z[2].xor(&one);
    let b: Vec<Vec<Kv>> = (0..4).map(|j| top(c, j + 1, if j < 3 { &x[j] } else { nf }, nb).split_off(3 * cc)).collect();
    let nfv = std::array::from_fn(|i| nf[i].v()); let sl = split_level(cc, &nfv, p); let mut v: Vec<u64> = (0..2 * d).map(|l| (l % d < if l < d { p.sib.len() } else { sl }) as u64).collect(); ov("onup", 0, &mut v);
    let mut on = bitv(c, "u.on.bit", &v); let mut up = on.split_off(d); mono(c, "u.on.mono", &on); mono(c, "u.up.mono", &up); on.push(zr.clone()); up.push(zr.clone()); let ch = xor(&on, &up);
    chk(c, "u.up.covers", |c| for l in 0..d { c.enforce(on[l].f(), ch[l].f(), &Fv::default()); }); chk(c, "u.nochain", |c| eq_if(c, &z[2], &ch[..d], &vec![zr.clone(); d]));
    let dg = |c: &Cx, b: &[Kv]| lin(c, 0, &[(&b[0], 4), (&b[1], 2), (&b[2], 1)]);
    chk(c, "u.chain", |c| for l in 0..d { let q: Vec<Kv> = (0..3).map(|j| dg(c, &b[j][3 * l..])).collect(); c.enforce(ch[l].f(), &Fv::pack(&q), &Fv::default()); });
    // digits at the split level
    let st: Vec<Kv> = (0..nl).map(|l| up[l].xor(if l == 0 { &one } else { &up[l - 1] })).collect();
    let mut g: Vec<Vec<Kv>> = (0..4).map(|j| { let q: Vec<Fv> = (0..nl).map(|l| Fv::pack(&b[j][3 * l..])).collect(); let mut v = st.iter().zip(&q).fold(F::ZERO, |s, (a, b)| s + b.v.mulk(a.v())).0; ov("dig", j, &mut v); let w = v.map(|v| c.word(v));
        chk(c, "u.digit", |c| { let pr: Vec<_> = st.iter().map(|s| s.f()).zip(&q).collect(); let m = nl.saturating_sub(8); let a = c.dot(pr[..m].iter().copied(), &Fv::pack(&w)); c.dot_is(&pr[m..], &a) }); w.to_vec() }).collect();
    chk(c, "u.differ", |c| { let q: Vec<Kv> = (0..3).map(|j| dg(c, &g[j])).collect(); let q = Fv::pack(&q); let i = c.elem(if q.v.is_zero() { F::ZERO } else { q.v.inv().mulk(sp.v()) }); c.enforce(&q, &i, sp.f()); });
    for j in 0..3 { g[j] = xor(&g[j], &g[3]); } let n1 = |x: &Kv| x.xor(&one);
    let mut eq = |a: usize, b: usize| { let q = xor(&g[a], &g[b]); let m = c.mulk(&n1(&q[0]), &n1(&q[1])); c.mulk(&m, &n1(&q[2])) }; let (e01, e02, e03, e12, e13, e23) = (eq(0, 1), eq(0, 2), eq(0, 3), eq(1, 2), eq(1, 3), eq(2, 3));
    let (a, bb, cq, dd) = (c.mulk(&e01, &e02), c.mulk(&e01.xor(&e02), &e03), c.mulk(&e12, &e13), c.mulk(&n1(&e03), &n1(&e13))); let first = [one.clone(), n1(&e01), c.mulk(&n1(&e02), &n1(&e12)), c.mulk(&dd, &n1(&e23))];
    let co = [e02.xor(&a), e03.xor(&bb), e13.xor(&cq), z[0].xor(&sp), z[0].xor(&z[1]), z[1].xor(&z[2])];
    let rows: [[Vec<(&Kv, &[Kv])>; 3]; 4] = [[vec![(&one, k[0])], vec![(&e01, k[1]), (&co[0], k[2]), (&co[1], nf)], vec![(&a, k[2]), (&bb, nf)]], [vec![(&one, k[1])], vec![(&e12, k[2]), (&co[2], nf)], vec![(&cq, nf)]],
        [vec![(&one, k[2])], vec![(&e23, nf)], vec![]], [vec![(&z[2], k[0]), (&co[3], nf)], vec![(&z[2], k[1]), (&co[4], nf)], vec![(&co[5], nf)]]];
    let nw: Vec<Dv> = rows.iter().enumerate().map(|(i, r)| { let mut v = r.iter().map(|t| mixv(t)).collect::<Vec<_>>().concat(); ov("leaf", i, &mut v); let (w, o) = leaf(c, tw, &v);
        chk(c, "u.leaf", |c| for s in 0..3 { let w = &w[4 * s..4 * s + 4]; if (s == 0 && i < 3) || r[s].is_empty() { for q in 0..4 { c.eqk(&w[q], r[s].first().map_or(&zr, |x| &x.1[q])); } } else { mix(c, &r[s], w) } }); o }).collect();
    let hot: Vec<Vec<Kv>> = (0..4).map(|a| { let mut h = vec![first[a].clone()]; for (i, bt) in g[a].iter().enumerate() { h = h.iter().flat_map(|u| { let m = if a == 0 && i == 0 { bt.clone() } else { c.mulk(u, bt) }; [u.xor(&m), m] }).collect(); } h }).collect();
    let nz_: Vec<Vec<Kv>> = nw.iter().map(|o| xor(o, &zd)).collect(); let mut lv = zr.clone(); for l in 0..nl { lv.acc(&st[l].scale(tw.lv * (cc + l) as u64)); } let mut pt = vec![];
    for q in 0..3 { let t: Vec<Vec<(&Kv, &[Kv])>> = (3 * q..8.min(3 * q + 3)).map(|j| (0..4).map(|a| (&hot[a][j], &nz_[a][..])).collect()).collect(); let mut v: Vec<u64> = t.iter().flat_map(|t| { let m = mixv(t); (0..4).map(move |i| m[i] ^ tw.z[i]) }).collect(); ov("child", q, &mut v);
        let tk = c.ck(tw.t(q, 0)).xor(&lv); let (w, o) = c.h(&tk, &std::array::from_fn(|i| v.get(i).map_or(In::Zero, |x| In::New(*x)))); chk(c, "u.child", |c| for (s, t) in t.iter().enumerate() { mix(c, t, &xor(&w[4 * s..4 * s + 4], &zd)); }); pt.extend(o); }
    let tk = c.ck(tw.t(3, 0)).xor(&lv); let nn = c.h(&tk, &std::array::from_fn(|i| In::Wire(&pt[i]))).1; let start = seld(c, &sp, &nw[3], &nn);
    let (mut o, mut o2) = (Dv::default(), start.clone());
    for l in (0..d).rev() { let r = route(c, tw, cc + l, &b[3][3 * l..]); let (off, beg) = (n1(&on[l]), on[l].xor(&on[l + 1])); let zo: Vec<Kv> = tw.z.iter().map(|w| off.scale(*w)).collect(); let t = [(&on[l + 1], &o[..]), (&beg, &lf[..])];
        let m = mixv(&t); let mut v: Dg = std::array::from_fn(|i| m[i] ^ zo[i].v()); ov("cur", l, &mut v); let cur = c.digest(&v); chk(c, "u.cur", |c| mix(c, &t, &xor(&cur, &zo)));
        let tp = tw.empty(cc + l); let q = digit(&nfv, cc + l) / 3; let em = [tw.z, if q == 2 { Z } else { tw.z }, tp[(q == 0) as usize], tp[2 - (q == 2) as usize]]; let s = p.sib.get(l).unwrap_or(&em);
        let (a0, m0) = node(c, "ua", l, &r.t[0], &cur, &r.e, &s[..2]); let (a1, m1) = node(c, "ub", l, &r.t[1], &m0, &r.f, &s[2..]); let (b0, n0) = node(c, "uc", l, &r.t[0], &o2, &r.e, &s[..2]); let (b1, n2) = node(c, "ud", l, &r.t[1], &n0, &r.f, &s[2..]);
        // below the old leaf the old calls open the all-empty node, so the siblings are empty
        chk(c, "u.empty", |c| { let e = c.cd(&tp[3]); eq_if(c, &off, &m1, &e) });
        // the selected slot differs by dl; two independent sums leave no room for the others
        for (a, b, x, y, e) in [(&a0, &b0, &cur, &o2, &r.e), (&a1, &b1, &m0, &n0, &r.f)] { let (w, dl) = (xor(a, b), xor(x, y)); chk(c, "u.sib.sum", |c| for i in 0..4 { c.eqk(&w[i].xor(&w[4 + i]).xor(&w[8 + i]), &dl[i]); });
            chk(c, "u.sib.wt", |c| { let s: Vec<Kv> = (0..4).map(|i| lin(c, 0, &[(&w[i], 3), (&w[4 + i], 12), (&w[8 + i], 48)])).collect(); c.enforce(e.f(), &pk(&dl[..3]), &pk(&s[..3])); c.enforce(e.f(), dl[3].f(), s[3].f()); }); }
        o = m1; o2 = seld(c, &up[l], &start, &n2); }
    chk(c, "u.root", |c| mix(c, &[(&on[0], &xor(&o, &lf))], &xor(rt, &lf))); o2 }
/// Class of an update node: k copies, each with r pairs of keys.
#[derive(Clone, Copy, Debug, PartialEq)] pub struct UClass { pub c: usize, pub n: usize, pub d: usize, pub k: usize, pub r: usize }
impl UClass { pub fn items(&self) -> usize { 2 * self.k * self.r / self.n } pub fn takes(&self, u: &Upd) -> bool { u.keys.len() == self.n && u.depth(self.c) <= self.d }
    /// for the wide shape of WIDE_CALLS calls
    pub fn wide(c: usize) -> Vec<UClass> { [(256, 9, 128), (256, 17, 128), (16, LEVELS - c, 64)].map(|(n, d, k)| UClass { c, n, d, k, r: (WIDE_CALLS / k - 1) / (8 * d + 19) }).to_vec() } }
pub const WIDE_CALLS: usize = 71680;
/// Digests H_U of all items; the caller has called c.parallel(.., k). Idle slots repeat slot 0.
pub fn items_in(c: &mut Cx, u: &UClass, w: &[Upd]) -> Vec<Dv> { let (tw, per, e) = (Tw::new(), u.n / 2, Upd::default()); let gr = u.k / per; let mut o: Vec<Vec<([Dv; 4], Kv)>> = vec![vec![]; u.items()]; let tk = |q: usize| chain_tweak(C_KD, q, per);
    let st: Vec<Vec<Dg>> = w.iter().map(|x| x.keys.chunks(2).enumerate().scan(kdom("kd"), |s, (q, p)| { let a = *s; *s = h3(tk(q), s, &p[0], &p[1]); Some(a) }).collect()).collect();
    for i in 0..u.k { c.copy(i, |c| for j in 0..u.r { let (it, q) = (j * gr + i / per, i % per); let n = if it < w.len() { it } else { 0 }; let x = w.get(n).unwrap_or(&e); let g = |v: &[Dg], i: usize| *v.get(i).unwrap_or(&Z); let dp = QPath::default();
        let mut v = [g(st.get(n).map_or(&[], |s| s), q), g(&x.keys, 2 * q), g(&x.keys, 2 * q + 1)].concat(); ov("kd", q, &mut v); let mut t = [tk(q)]; ov("tk", q, &mut t); let t = c.word(t[0]); let (m, s) = c.h(&t, &std::array::from_fn(|i| In::New(v[i]))); let r0 = c.digest(&g(&x.run, 2 * q));
        let r1 = u_in(c, &tw, u.c, u.d, &r0, &m[4..8], x.paths.get(2 * q).unwrap_or(&dp)); let r2 = u_in(c, &tw, u.c, u.d, &r1, &m[8..], x.paths.get(2 * q + 1).unwrap_or(&dp)); o[it].push(([std::array::from_fn(|i| m[i].clone()), s, r0, r2], t)); }); }
    o.iter().map(|v| { chk(c, "u.kd.tweak", |c| for (q, x) in v.iter().enumerate() { let k = c.ck(tk(q)); c.eqk(&x.1, &k); }); let v: Vec<_> = v.iter().map(|x| &x.0).collect(); let k0 = c.cd(&kdom("kd")); chk(c, "u.kd.start", |c| c.eqd(&v[0][0], &k0)); for p in v.windows(2) { chk(c, "u.kd.link", |c| c.eqd(&p[0][1], &p[1][0])); chk(c, "u.rt.link", |c| c.eqd(&p[0][3], &p[1][2])); }
        let (n, z) = (c.ck(u.n as u64 | (u.c as u64 * on("item.c") as u64) << 32), Dv::default()); tchain_in(c, "U", C_U, &[W(&[n]), W(if on("item.root") { &v[0][2] } else { &z }), W(&v[per - 1][3]), W(if on("item.kd") { &v[per - 1][1] } else { &z })]).1 }).collect() }
pub fn tchain_in(c: &mut Cx, dom: &'static str, tag: u64, a: &[A]) -> (Vec<Kv>, Dv) { let v = ins(a); let n = v.len(); let m = (n + 7) / 8; let mut it = v.into_iter(); let (mut s, mut o) = (c.cd(&kdom(dom)), vec![]);
    for i in 0..m { let t = c.ck(chain_tweak(tag, i, m)); let k = s.clone(); let r = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } })); o.extend_from_slice(&r.0[4..]); s = r.1; } o.truncate(n); (o, s) }
