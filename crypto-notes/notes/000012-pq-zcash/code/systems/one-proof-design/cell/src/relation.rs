//! The relation E of Appendix B. One code path checks a witness, writes it out, and records the constraints.
//! Every check has a name, so that a test can delete it; selectors are whole words, so that a test can feed other values than bits.
use crate::values::*;
use base::*;
use prover::circuit::*;
/// The 48 words of a fact.
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Fact { pub head: u64, pub out: u64, pub rt: Dg, pub cm: [Dg; 2], pub nf: [Dg; 2], pub lk: [Dg; 2], pub m: [Dg; 3] }
impl Fact {
    pub fn head(first: bool, last: bool, i: usize) -> u64 { 3 | (first as u64) << 8 | (last as u64) << 9 | 1 << (32 + i) }
    pub fn words(&self) -> Vec<u64> { [&[self.head, self.out][..], &self.rt, &self.cm[0], &self.cm[1], &self.m[0], &self.lk[0], &self.lk[1], &self.m[1], &self.m[2], &[0; 6], &self.nf[0], &self.nf[1]].concat() }
    pub fn digest(&self) -> Dg { kh("st", &self.words()) }
}
#[derive(Clone, Default, Debug)]
pub struct Action { pub pol: Dg, pub nk: Ex, pub bl: Ex, pub note: Note, pub meta: Meta, pub path: Path, pub out: Note, /** one-hot, over the checks */ pub pick: Vec<u64> }
#[derive(Clone, Default, Debug)]
pub struct Check { pub t: u64, pub mask: Mask, pub kd: Dg, pub salt: Dg, /** position bit and sibling, from the leaf up */ pub path: Path, pub cont: u64, pub sig: Vec<u64> }
#[derive(Clone, Default, Debug)]
pub struct Wit { pub fd: Dg, pub fact: Fact, pub span: u64, pub a: u64, pub b: u64, /** class 1, class 2 */ pub class: [u64; 2],
    /** the two words committed first: the fee gates in the first cell, else the sum that enters and nothing */ pub e: [u64; 2], pub em: [Mask; 2], pub next: Mask, /** split cells only */ pub tie: Mask,
    pub act: [Action; 2], pub chk: Vec<Check>, /** the simulation trapdoor: a preimage of the target, and the item to publish */ pub sim: Option<([u64; 8], Dg)> }
/// r signature checks, the tree's depth, and the trapdoor's target (zero; tests set another).
#[derive(Clone, Copy, Debug)]
pub struct Params { pub r: usize, pub depth: usize, pub td: Dg, pub part: Part }
impl Params { pub fn new(r: usize) -> Params { Params { r, depth: DEPTH, td: Z, part: Part::Whole } } }
/// The option that splits a cell in two proofs. Both open tie, a commitment to the two policies and the span, which takes the place of the nonce rk.
/// The value proof's fact holds it in four of the six zero words, and the authority proof's fact is (4, m_0, m_1, m_2, tie).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Part { Whole, Value, Authority }
impl Wit {
    pub fn tie(&self) -> Dg { comh("rk", &[&self.act[0].pol[..], &self.act[1].pol, &[self.span]].concat(), &self.tie) }
    pub fn split(f: &Fact, tie: &Dg) -> [Dg; 2] { let mut w = f.words(); w[34..38].copy_from_slice(tie); [kh("st", &w), kh("st", &[&[4][..], &f.m.concat(), tie].concat())] }
}

fn dv(w: &[Kv]) -> Dv { std::array::from_fn(|i| w[i].clone()) }
fn zero(c: &mut Cx, n: &'static str, x: &Kv) { chk(c, n, |c| c.eqk(x, &Kv::default())); }
fn zero_if(c: &mut Cx, n: &'static str, g: &Kv, x: &Kv) { chk(c, n, |c| c.enforce(g.f(), x.f(), &Fv::default())); }
fn within(c: &mut Cx, n: &'static str, v: &Kv, m: u64) { let e = andc(c, v, !m); zero(c, n, &e); }
fn add(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).0 }
fn sub(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let (f, one) = (c.ck(!0), c.ck(1)); c.alu(x, &y.xor(&f), &one).0 }
fn lt(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.less(&[x.clone()], &[y.clone()]) }
fn pack(w: &[Kv]) -> Fv { let mut v = w.to_vec(); v.resize(3, Kv::default()); Fv::pack(&v) }
/// A wire, or with the check n deleted the words of the hint n.
fn wire<'a>(n: &'static str, w: &'a [Kv], keep: &'a mut Vec<u64>) -> A<'a> { if on(n) { A::W(w) } else { *keep = hint(n, &w.iter().map(|x| x.v()).collect::<Vec<_>>()); A::N(keep) } }
fn comh_in(c: &mut Cx, g: &'static str, a: &[A], s: &Mask) -> (Vec<Kv>, Dv) { let (w, d) = hk_in(c, g, a); (w, com_in(c, g, "", &d, A::N(s))) }
const OUT: [&str; 2] = ["out.0", "out.1"];
/// x = sum of p_j y_j, word by word
fn select(c: &mut Cx, p: &[Kv], y: &[&[Kv]], x: &[Kv]) { for o in (0..x.len()).step_by(3) { let e = (o + 3).min(x.len()); let y: Vec<Fv> = y.iter().map(|y| pack(&y[o..e])).collect(); let g: Vec<(&Fv, &Fv)> = p.iter().map(|p| p.f()).zip(&y).collect();
    let h = (g.len() - 1) / 8 * 8; let s = c.dot(g[..h].iter().cloned(), &pack(&x[o..e])); c.dot_eq(&g[h..], &s); } }
const V: u64 = VMAX - 1;

/// The value rules of one action, but for membership: returns the input's policy, its entry and worth, and the output's value.
fn action(c: &mut Cx, j: usize, q: &Action, nf: &[Kv], cm: &[Kv]) -> (Dv, Dv, Kv, Kv) {
    let (z, mut h) = ([Kv::default()], std::array::from_fn::<Vec<u64>, 7, _>(|_| vec![])); let [h0, h1, h2, h3, h4, h5, h6] = h.each_mut();
    let (k, ow) = comh_in(c, "ow", &[A::N(&q.nk.v), A::N(&q.pol)], &q.nk.s);
    let (b, pk) = comh_in(c, "pk", &[wire("spend.ow", &ow, h0), A::N(&q.bl.v)], &q.bl.s);
    let (n, cs) = comh_in(c, "cm", &[wire("spend.ver", &z, h1), A::N(&[q.note.v]), A::N(&q.note.rho), A::N(&q.note.rcm.v), wire("spend.pk", &pk, h2)], &q.note.rcm.s);
    let (e, lam) = hk_in(c, "leaf", &[wire("spend.cm", &cs, h3), A::N(&q.meta)]);
    let mut kn = vec![Kv::default(); 4];
    for (j, key) in [&k[..4], &n[6..10], &b[4..]].into_iter().enumerate() { for (a, y) in kn.iter_mut().zip(prf33_in(c, key, &lam, j as u8, 4)) { a.acc(&y); } }
    let s = prf33_in(c, &kn, &lam, 3, 12); let f = com_in(c, "nf", "", &lam, wire("spend.mask", &s, h4)); chk(c, "spend.nf", |c| c.eqd(&f, &dv(nf)));
    let (v, mode, amt) = (&n[1], &e[4], &e[5]);
    within(c, "spend.v", v, V); within(c, "spend.amt", amt, V); chk(c, "spend.mode", |c| c.enforce(mode.f(), mode.f(), mode.f())); zero_if(c, "spend.mint", mode, v);
    let (l, proved) = (lt(c, v, amt), not(c, mode)); zero_if(c, "spend.le", &proved, &l);
    let d = sub(c, v, amt); let val = c.selk(mode, &d, amt);
    let (o, co) = hk_in(c, "cm", &[wire("out.ver", &z, h5), A::N(&[q.out.v]), wire("out.rho", nf, h6), A::N(&q.out.rcm.v), A::N(&q.out.pk)]); let co = com_in(c, "cm", OUT[j], &co, A::N(&q.out.rcm.s));
    chk(c, "out.cm", |c| c.eqd(&co, &dv(cm))); within(c, "out.v", &o[1], V);
    (dv(&k[4..]), lam, val, o[1].clone())
}
/// One signature check: returns the policy, its threshold and the seat.
fn check_one(c: &mut Cx, q: &Check, msg: &Dv) -> (Dv, Kv, Kv) {
    let (k, mut cur) = hk_in(c, "pl", &[A::N(&q.kd), A::N(&q.salt)]); let mut seat = Kv::default();
    for l in 0..4 { let (i, s) = q.path.get(l).cloned().unwrap_or((0, Z)); let (key, lf) = (c.cd(&kdom(PN[l])), c.ck(prover::hash::LF));
        // position 2 is for tests: a selector that is no bit and selects no child
        let b = bit(c, "seat.bit", if i == 2 { prover::field::kinv(5) } else { i as u64 }); let m = match i { 2 => [hint("seat.left", &Z).try_into().unwrap(), s], 1 => [s, val(&cur)], _ => [val(&cur), s] };
        seat = seat.xor(&b.scale(1 << l)); let e = c.ck(12).xor(&b.scale(60));
        cur = c.compress(&Kv::default(), &lf, &std::array::from_fn(|j| if j < 4 { In::Wire(&key[j]) } else { In::New(m[j / 4 - 1][j % 4]) }), Some((&cur, e))).1; }
    let (alg, mut h0, mut h1) = ([c.ck(ALG)], vec![], vec![]);
    let (w, pol) = comh_in(c, "pol", &[wire("key.alg", &alg, &mut h0), A::N(&[q.t]), wire("key.root", &cur, &mut h1)], &q.mask);
    chk(c, "key.sig", |c| sigrows::one_call::verify_in(c, 24, &k[..4], msg, &q.sig));
    (pol, w[1].clone(), seat)
}
/// The first word, the span, the links and the two actions, on the words x of the fact. Returns the inputs' policies, entries and worths.
fn value(c: &mut Cx, w: &Wit, x: &[Kv], mu: &Kv) -> (Vec<Dv>, Vec<(Dv, Kv)>) {
    let (fw, z) = (w.fact.words(), Kv::default());
    let (out, cm, lk, nf) = (&x[1], [&x[6..10], &x[10..14]], [&x[18..22], &x[22..26]], [&x[40..44], &x[44..48]]);
    // the first word
    let hd = hint("head", &[fw[0] >> 8 & 1, fw[0] >> 9 & 1, fw[0] >> 32]);
    let (first, last, at) = (bit(c, "head.bit", hd[0]), bit(c, "head.bit", hd[1]), c.word(hd[2])); within(c, "head.at", &at, (1 << 32) - 1);
    let y = x[0].xor(&c.ck(3)).xor(&first.scale(1 << 8)).xor(&last.scale(1 << 9)).xor(&at.scale(1 << 32)); zero(c, "head.sum", &y);
    let (later, more) = (not(c, &first), not(c, &last));
    // the span
    let (a, b, one) = (bit(c, "span.bit", w.a), bit(c, "span.bit", w.b), c.ck(1));
    let here = and(c, mu, &at); zero(c, "span.has", &here.xor(&at));
    let lo = sub(c, &at, &one); let hi = lo.xor(&at).xor(&c.ck(!0)); let (below, above, na, nb) = (and(c, mu, &lo), and(c, mu, &hi), not(c, &a), not(c, &b));
    zero_if(c, "span.below", &na, &below); zero_if(c, "span.above", &nb, &above); zero_if(c, "span.first", &first, &a); zero_if(c, "span.last", &last, &b);
    let tie = |c: &mut Cx, n: &'static str, s: &Kv| if on(n) { c.mulk(s, mu) } else { c.word(hint(n, &[0])[0]) };
    let (am, bm) = (tie(c, "link.span.in", &a), tie(c, "link.span.out", &b));
    // what enters: the fee gates, or the link
    let e = [c.word(w.e[0]), c.word(w.e[1])];
    let g1 = com_in(c, "lk", "", &[e[0].clone(), am, z.clone(), z.clone()], A::N(&w.em[0])); let g2 = com_in(c, "lk", "", &[e[1].clone(), z.clone(), z.clone(), z.clone()], A::N(&w.em[1]));
    let fg = hk_in(c, "fg", &[A::W(&g1), A::W(&g2)]).1;
    chk(c, "gate.open", |c| eq_if(c, &first, &fg, lk[0])); chk(c, "link.in", |c| eq_if(c, &later, &g1, lk[0])); zero_if(c, "head.out", &later, out);
    let off = c.ck(OFF); let u0 = sub(c, &off, out); let mut u = c.selk(&first, &e[0], &u0); within(c, "sum.in", &u, !0 >> 1);
    // the two actions
    let (mut pol, mut inp) = (vec![], vec![]);
    for j in 0..2 { let (q, lam, val, v) = action(c, j, &w.act[j], nf[j], cm[j]); pol.push(q); inp.push((lam, val.clone()));
        if j == 0 { for e in &e { let l = lt(c, &v, e); zero_if(c, "gate.le", &first, &l); } }
        let s = add(c, &u, &val); u = sub(c, &s, &v); within(c, "sum.range", &u, !0 >> 1); }
    let next = com_in(c, "lk", "", &[u.clone(), bm, z.clone(), z.clone()], A::N(&w.next));
    zero_if(c, "end.sum", &last, &u.xor(&off)); chk(c, "end.zero", |c| eq_if(c, &last, lk[1], &[z.clone(), z.clone(), z.clone(), z.clone()])); chk(c, "link.out", |c| eq_if(c, &more, &next, lk[1]));
    (pol, inp)
}
/// Levels lo..lo + n of a path.
fn climb_part(c: &mut Cx, x: &Dv, p: &Path, lo: usize, n: usize) -> Dv { climb_in(c, x, &p.iter().skip(lo).cloned().collect(), n) }
/// The message for a hidden class: returns it with the span.
fn signed(c: &mut Cx, w: &Wit, m: [&[Kv]; 3]) -> (Dv, Kv) {
    let (s1, s2) = (bit(c, "class.bit", w.class[0]), bit(c, "class.bit", w.class[1])); zero_if(c, "class.one", &s1, &s2);
    let mv = hint("class.pick", &(0..4).map(|i| { let k = prover::field::kmul; m[0][i].v() ^ k(s1.v(), m[0][i].v() ^ m[1][i].v()) ^ k(s2.v(), m[0][i].v() ^ m[2][i].v()) }).collect::<Vec<_>>());
    let (g, msg) = hk_in(c, "msg", &[A::N(&mv), A::N(&[w.span])]); let s0 = not(c, &s1.xor(&s2)); chk(c, "class.pick", |c| select(c, &[s0, s1, s2], &m, &g[..4]));
    (msg, g[4].clone())
}
/// The checks, the count and the picks. The checks are copies of one circuit, and extra runs inside copy j.
fn authority(c: &mut Cx, p: &Params, w: &Wit, msg: &Dv, pol: &[Dv], mut extra: impl FnMut(&mut Cx, usize)) {
    let (none, mut ck, mut short, z, one) = (Check::default(), Vec::<(Dv, Kv, Kv)>::new(), vec![], Kv::default(), c.ck(1)); let mut ct = one.clone();
    for j in 0..p.r { let q = w.chk.get(j).unwrap_or(&none); let k = c.copy(j, |c| { extra(c, j); check_one(c, q, msg) });
        if j > 0 { let (cont, pr) = (bit(c, "count.bit", q.cont), &ck[j - 1]); chk(c, "count.policy", |c| eq_if(c, &cont, &k.0, &pr.0));
            let l = lt(c, &pr.2, &k.2); let l = not(c, &l); zero_if(c, "count.seat", &cont, &l);
            let up = add(c, &ct, &one); ct = if on("count.step") { c.selk(&cont, &one, &up) } else { c.word(hint("count.step", &[1; 16])[j]) }; }
        short.push([ct.xor(&k.1)]); ck.push(k); }
    // each action picks a check j <= 14: weights with eta_j (eta_0 + .. + eta_(j-1)) = 0 and sum 1 are one-hot
    for j in 0..2 { let n = p.r.min(15); let (mut eta, mut s) = (vec![], z.clone());
        for i in 0..n { let v = *w.act[j].pick.get(i).unwrap_or(&0); let y = if i + 1 < n || !on("pick.sum") { c.word(v) } else { not(c, &s) }; if i > 0 { zero_if(c, "pick.one", &y, &s); } s = s.xor(&y); eta.push(y); }
        chk(c, "pick.policy", |c| select(c, &eta, &ck[..n].iter().map(|k| &k.0[..]).collect::<Vec<_>>(), &pol[j]));
        chk(c, "pick.count", |c| select(c, &eta, &short[..n].iter().map(|k| &k[..]).collect::<Vec<_>>(), &[z.clone()])); }
}
/// Returns the published item.
pub fn relation(c: &mut Cx, p: &Params, w: &Wit) -> Dg {
    let (fw, tie) = (w.fact.words(), if p.part == Part::Whole { vec![] } else { hint("tie", &w.tie()) });
    let fact = match p.part {
        Part::Whole => { let (x, d) = hk_in(c, "st", &[A::N(&fw[..34]), A::Z(6), A::N(&fw[40..])]);
            let (msg, mu) = signed(c, w, [&x[14..18], &x[26..30], &x[30..34]]); let (pol, inp) = value(c, w, &x, &mu);
            // the paths are cut in equal parts, one to a copy, which lends the checks their spare words
            let (m, mut ends) = (p.r / 2, Vec::<[Dv; 2]>::new()); let n = p.depth / m; let low: Vec<Dv> = (0..2).map(|j| climb_part(c, &inp[j].0, &w.act[j].path, 0, p.depth % m)).collect();
            authority(c, p, w, &msg, &pol, |c, i| { let from = val(if i % m == 0 { &low[i / m] } else { &ends[i - 1][1] }); let h = hint("path.join", &[]); let a = c.digest(&if h.is_empty() || i != 1 { from } else { h.try_into().unwrap() });
                let b = climb_part(c, &a, &w.act[i / m].path, p.depth % m + i % m * n, n); ends.push([a, b]); });
            for i in 0..p.r { let from = if i % m == 0 { &low[i / m] } else { &ends[i - 1][1] }; chk(c, "path.join", |c| c.eqd(from, &ends[i][0])); }
            for j in 0..2 { chk(c, "member", |c| eq_if(c, &inp[j].1, &ends[j * m + m - 1][1], &x[2..6])); } d }
        Part::Value => { let (x, d) = hk_in(c, "st", &[A::N(&fw[..34]), A::N(&tie), A::Z(2), A::N(&fw[40..])]); let mu = c.word(w.span); let (pol, inp) = value(c, w, &x, &mu);
            for j in 0..2 { let top = climb_in(c, &inp[j].0, &w.act[j].path, p.depth); chk(c, "member", |c| eq_if(c, &inp[j].1, &top, &x[2..6])); }
            let t = comh_in(c, "rk", &[A::W(&pol[0]), A::W(&pol[1]), A::W(&[mu])], &w.tie).1; chk(c, "tie", |c| c.eqd(&t, &dv(&x[34..38]))); d }
        Part::Authority => { let kind = [c.ck(4)]; let (x, d) = hk_in(c, "st", &[A::W(&kind), A::N(&w.fact.m.concat()), A::N(&tie)]); let (msg, mu) = signed(c, w, [&x[1..5], &x[5..9], &x[9..13]]);
            let (q, t) = comh_in(c, "rk", &[A::N(&w.act[0].pol), A::N(&w.act[1].pol), A::W(&[mu])], &w.tie); chk(c, "tie", |c| c.eqd(&t, &dv(&x[13..17]))); authority(c, p, w, &msg, &[dv(&q[..4]), dv(&q[4..8])], |_, _| ()); d } };
    // the item, or the trapdoor
    let id = [c.ck(ID), Kv::default()]; let it = hk_in(c, "agg", &[A::W(&id), A::N(&w.fd), A::W(&fact)]).1;
    let (pre, out) = w.sim.unwrap_or(([0; 8], val(&it))); let sim = bit(c, "td.bit", hint("sim", &[w.sim.is_some() as u64])[0]);
    let (ov, real, td) = (c.digest(&out), not(c, &sim), c.cd(&p.td)); let y = hk_in(c, "td", &[A::N(&pre)]).1;
    chk(c, "td.item", |c| eq_if(c, &real, &ov, &it)); chk(c, "td.preimage", |c| eq_if(c, &sim, &y, &td));
    for k in 0..4 { c.public(1 + k, &ov[k]); }
    out
}
/// Evaluates every constraint; Err names the checks that fail.
pub fn check(p: &Params, w: &Wit) -> Result<Dg, Vec<&'static str>> { failed(); let mut c = Cx::native(); let d = relation(&mut c, p, w); let f = failed(); if c.ok { Ok(d) } else { Err(f) } }
