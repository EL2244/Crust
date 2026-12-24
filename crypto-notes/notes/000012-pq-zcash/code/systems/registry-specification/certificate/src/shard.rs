//! One shard: a segment of the key chain, an aligned subtree of the sorted tile, and both products.
use base::*; use prover::{circuit::*, field::*}; use payment::{tile::*, tree::pads};
/// chain start 0..4, end 4..8, subtree root 8..12, padding root 12..16, first key 16..20, last key 20..24, input product 24..27, output product 27..30, challenges 30..36, level 36
pub const PAY: usize = 37;
pub fn keys(s: usize) -> usize { 2 * 3usize.pow(s as u32) }
/// fewer input than output keys per shard, so the chain fixes the number of shards
pub fn groups(s: usize) -> usize { (keys(s) - 1) / 8 }
/// hint: (index, selectors) overrides the comparison selectors; gap: (leaf, key) overrides a leaf's first key; link: (call, state) overrides a chain state
#[derive(Clone, Default)] pub struct Job { pub st: Dg, pub inp: Vec<Key>, pub out: Vec<Key>, pub g: [u64; 6], pub hint: Option<(usize, [u64; 3])>, pub gap: Option<(usize, Key)>, pub link: Option<(usize, Dg)> }
fn unit(c: &mut Cx, t: &Kv, a: &[A]) -> ([Kv; 12], Dv) { let mut it = ins(a).into_iter(); c.h(t, &std::array::from_fn(|_| it.next().unwrap())) }
/// product as three words
fn mulw(c: &mut Cx, a: &Fv, b: &Fv) -> Vec<Kv> { let w: Vec<Kv> = (a.v * b.v).0.iter().map(|x| c.word(*x)).collect(); c.enforce(a, b, &Fv::pack(&w)); w }
fn prod(c: &mut Cx, g: &[Fv; 2], k: &[Kv]) -> Vec<Kv> { let one = c.cf(F::ONE); let f: Vec<Fv> = k.chunks(4).map(|k| { let l = Fv::pack(&k[1..]); if on("shard.top") { c.dot([(&g[1], k[0].f()), (&one, &l)], &g[0]) } else { g[0].add(&l) } }).collect(); let mut a = f[0].clone(); for x in &f[1..f.len() - 1] { a = c.mul(&a, x); } mulw(c, &a, &f[f.len() - 1]) }
/// a <= b with one adder: e1, e2, e3 skip equal leading words
fn sorted(c: &mut Cx, a: &[Kv], b: &[Kv], e: &[Kv; 3]) { let z = Kv::default(); let (mut x, mut y) = (a[0].clone(), b[0].clone());
    for (i, n) in [(1, ["shard.e2.bit", "shard.e2.e1"]), (2, ["shard.e3.bit", "shard.e3.e2"])] { let (u, v) = (if on(n[0]) { e[i].clone() } else { z.clone() }, on(n[1])); let was = [u.clone(), if v { e[i - 1].clone() } else { z.clone() }, z.clone()];
        c.enforce(e[i].f(), &Fv::pack(&was), &Fv::pack(&[u, if v { e[i].clone() } else { z.clone() }, z.clone()])); }
    for i in 0..3 { let d = [a[i].xor(&a[i + 1]), b[i].xor(&b[i + 1]), if on(["shard.eq0", "shard.eq1", "shard.eq2"][i]) { a[i].xor(&b[i]) } else { z.clone() }];
        let m = [c.word(kmul(e[i].v(), d[0].v())), c.word(kmul(e[i].v(), d[1].v())), z.clone()]; c.enforce(e[i].f(), &Fv::pack(&d), &Fv::pack(&m)); x = x.xor(&m[0]); y = y.xor(&m[1]); }
    let (f, cin) = (c.ck(!0), if on("shard.strict") { not(c, &e[2]) } else { z.clone() }); let co = c.alu(&x, &y.xor(&f), &cin).1; chk(c, "shard.sorted", |c| c.eqk(&co, &z)); }
pub fn shard(c: &mut Cx, s: usize, j: &Job) -> Vec<u64> { let (m, n) = (keys(s), groups(s)); let (mut iw, mut out) = (j.inp.concat(), j.out.clone()); iw.resize(32 * n, !0); out.resize(m + 1, KMAX);
    let gw: Vec<Kv> = j.g.iter().map(|x| c.word(*x)).collect(); let g = [Fv::pack(&gw), Fv::pack(&gw[3..])]; let st0 = c.digest(&j.st); let (mut st, mut ik, t) = (st0.clone(), vec![], c.ck(app(D_STREAM, 0)));
    for (i, w) in iw.chunks(8).enumerate() { let v = match j.link { Some((q, d)) if q == i => d, _ => val(&st) }; let r = unit(c, &t, &[A::N(&v), A::N(w)]); chk(c, "shard.link", |c| for q in 0..4 { c.eqk(&r.0[q], &st[q]); }); ik.extend_from_slice(&r.0[4..]); st = r.1; }
    ik.resize(4 * m, c.ck(!0)); let num = prod(c, &g, &ik); let (t, mut ok, mut row, mut first): (_, Vec<Kv>, _, _) = (c.ck(app(D_TILE, 0)), vec![], vec![], vec![]);
    for l in 0..m / 2 { let mut k = out[2 * l..2 * l + 3].to_vec(); if let Some((q, x)) = j.gap { if q == l { k[0] = x; } } let r = unit(c, &t, &[A::N(&k.concat())]);
        if l == 0 { first = r.0[..4].to_vec() } else { chk(c, "shard.overlap", |c| for q in 0..4 { c.eqk(&r.0[q], &ok[ok.len() - 4 + q]); }); }
        let e: Vec<[Kv; 3]> = (0..2).map(|q| { let (a, b) = (k[q], k[q + 1]); let h = match j.hint { Some((i, x)) if i == 2 * l + q => x, _ => [1, 2, 3].map(|n| (a[..n] == b[..n]) as u64) }; h.map(|x| c.word(x)) }).collect();
        // squaring is additive: (a + bY)^2 = a^2 + b^2 Y^2
        let p = Fv::pack(&[e[0][0].clone(), e[1][0].clone(), Kv::default()]); chk(c, "shard.e1.bit", |c| c.enforce(&p, &p, &Fv::pack(&[e[0][0].clone(), Kv::default(), e[1][0].clone()])));
        for q in 0..2 { sorted(c, &r.0[4 * q..], &r.0[4 * q + 4..], &e[q]); } ok.extend_from_slice(&r.0[4..]); row.push(r.1); }
    let den = prod(c, &g, &ok); for l in 1..=s { row = row.chunks(3).map(|x| c.hw(app(D_TILE, l as u64), &x.concat())).collect(); }
    let pay = [&st0[..], &st, &row[0], &c.cd(&pads(D_TILE, s)[s]), &first, &ok[4 * m - 4..], &num, &den, &gw, &[c.ck(s as u64)]].concat(); let d = hchain_in(c, "cpay", D_CERT, &[A::W(&pay)]).1;
    for i in 0..7 { c.public(1 + i, d.get(i).unwrap_or(&Kv::default())); } pay.iter().map(|x| x.v()).collect() }
/// Merge 3^a payloads of one level; child 0 always counts.
pub fn combine(c: &mut Cx, p: &[Vec<Kv>], on: &[u64]) -> Vec<Kv> { let mut o = p[0].clone(); let (z, one) = (Kv::default(), c.ck(1)); let (max, e1) = (vec![c.ck(!0); 4], [one.clone(), z.clone(), z.clone()]); let mut row = vec![o[8..12].to_vec()];
    for (i, q) in p.iter().enumerate().skip(1) { let b = bit(c, "comb.on.bit", *on.get(i).unwrap_or(&0)); let nb = not(c, &b);
        chk(c, "comb.chain", |c| eq_if(c, &b, &o[4..8], &q[..4])); chk(c, "comb.edge", |c| eq_if(c, &b, &o[20..24], &q[16..20])); chk(c, "comb.off.max", |c| eq_if(c, &nb, &o[20..24], &max));
        chk(c, "comb.gamma", |c| for w in 30..36 { c.eqk(&o[w], &q[w]); }); chk(c, "comb.level", |c| c.eqk(&o[36], &q[36])); row.push(sel(c, &b, &o[12..16], &q[8..12]));
        for r in [4..8, 20..24] { let v = sel(c, &b, &o[r.clone()], &q[r.clone()]); o[r].clone_from_slice(&v); }
        for r in [24..27, 27..30] { let f = sel(c, &b, &e1, &q[r.clone()]); let v = mulw(c, &Fv::pack(&o[r.clone()]), &Fv::pack(&f)); o[r].clone_from_slice(&v); } }
    while row.len() > 1 { o[36] = c.alu(&o[36], &one, &z).0; chk(c, "comb.level.range", |c| { c.bits(&o[36], 0, 6); }); let t = o[36].xor(&c.ck(app(D_TILE, 1) ^ 1));
        row = row.chunks(3).map(|x| unit(c, &t, &[A::W(&x.concat())]).1.to_vec()).collect(); let v = unit(c, &t, &[A::W(&o[12..16]), A::W(&o[12..16]), A::W(&o[12..16])]).1; o[12..16].clone_from_slice(&v); }
    o[8..12].clone_from_slice(&row[0]); o }
