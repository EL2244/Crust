//! Host: the payment relation of the shared crate "payment", for two inputs and two outputs.
//! This follows payment::leaf::leaf, with the same names for its checks, but returns the statement's digest and the payee's note commitment as wires.
use auth::{auth_in, Signer, SignMode, Single, TEST}; use base::*; use payment::{leaf::*, ledger::*, schedule::{Params, LADDER, T}, tx::*, wallet::*}; use prover::circuit::*;

pub const CLASS: Class = Class { ins: 2, outs: 2, bus: false };
pub fn host(c: &mut Cx, p: &Params, w: &Wit) -> (Dv, Dv) { let (zero, one) = (Kv::default(), [c.ck(1)]); let mut xv = w.x.clone(); xv.resize(CLASS.words(), 0);
    let (x, d) = hchain_in(c, "stmt", D_STMT, &[A::N(&xv)]); let shape = [0, 2, 2].map(|v| c.ck(v)); chk(c, "class", |c| for i in 0..3 { c.eqk(&x[i], &shape[i]); }); let fl = bits(c, ["flags.bit", "flags.sum"], &x[3], 0, 5);
    let (lo, hi) = (c.word(w.lo), c.word(w.hi)); let (l1, l2) = (lt(c, &x[4], &lo), lt(c, &hi, &x[4])); chk(c, "range.lo", |c| c.eqk(&l1, &zero)); chk(c, "range.hi", |c| c.eqk(&l2, &zero));
    let pol = auth_in(c, &w.auth, &dv(&x[24..]), &lo, &hi, &x[29], &x[5]);
    let (theta, th) = hk_in(c, "th", &[A::N(&w.theta), A::W(&x[20..24])]); let s = Sh { asset: c.word(w.asset), x, fl, th, pol }; let x = &s.x;
    let mut ins: Vec<InO> = vec![]; for l in 0..2 { let mut m = Meter(vec![], c.n.hash); let o = input(c, p, &s, l, w.ins.get(l).unwrap_or(&InW::default()), ins.last(), &mut m); ins.push(o); }
    implies(c, "port.ckpt", &s.fl[3], &ins[1].ckpt); chk(c, "port.ck", |c| eq_if(c, &s.fl[3], &ins[1].ck, &x[45..49]));
    let mut net = [0, 1].map(|q| add(c, &ins[0].val[q], &ins[1].val[q])); net[0] = sub(c, &net[0], &x[7]);
    for (k, l) in w.link.iter().enumerate() { let asset = [s.asset.clone()]; let (a, d) = hk_in(c, "lk", &[A::N(&l.salt), A::W(&asset), A::N(&l.u)]); let (off, o) = (not(c, &s.fl[k]), c.ck(OFF));
        chk(c, ["link.in", "link.out"][k], |c| eq_if(c, &s.fl[k], &d, &x[33 + 4 * k..])); chk(c, ["link.in.off", "link.out.off"][k], |c| eq_if(c, &off, &a[5..], &[o.clone(), o]));
        for q in 0..2 { let e = andc(c, &a[5 + q], 1 << 63); chk(c, "link.range", |c| c.eqk(&e, &zero)); net[q] = if k == 0 { add(c, &net[q], &a[5 + q]) } else { sub(c, &net[q], &a[5 + q]) }; } }
    // output 0 is the fee note, and output 1 is the payee's note
    let out = |c: &mut Cx, o: usize| { let nt = w.outs.get(o).map_or(Note::default(), |x| x.note); let (a, cm) = hk_in(c, "cm", &[A::W(&one), A::N(&[nt.a, nt.v]), A::N(&nt.rcm), A::N(&nt.pk)]);
        range(c, "out.range", &a[2]); chk(c, "out.cm", |c| c.eqd(&cm, &dv(&x[XH + 20 + 4 * o..]))); (a[1].clone(), a[2].clone(), cm) };
    let (asset, v0, _) = out(c, 0); chk(c, "out.fee.asset", |c| c.eqk(&asset, &zero)); net[0] = sub(c, &net[0], &v0);
    let (asset, v, cm) = out(c, 1); let co = bit(c, "out.coord.bit", w.outs.get(1).map_or(0, |x| x.coord)); chk(c, "out.asset", |c| c.enforce(co.f(), s.asset.f(), asset.f())); let v1 = c.mulk(&co, &v); net = [sub(c, &net[0], &v.xor(&v1)), sub(c, &net[1], &v1)];
    let g: Vec<Kv> = w.cap.iter().map(|b| bit(c, "cap.bit", *b)).collect(); let top = |j: usize| 1u64 << T[j].ilog2(); let (mut kw, mut p1, mut p2) = (zero.clone(), c.ck(top(LADDER)), c.ck(T[LADDER] ^ top(LADDER)));
    for j in 0..LADDER { kw = kw.xor(&g[j].scale(1 << j)); p1 = p1.xor(&g[j].scale(top(j) ^ top(j + 1))); p2 = p2.xor(&g[j].scale(T[j] ^ top(j) ^ T[j + 1] ^ top(j + 1))); if j > 0 { implies(c, "cap.monotone", &g[j - 1], &g[j]); } }
    let (c1, c2) = (c.mulk(&x[6], &p1), c.mulk(&x[6], &p2)); let cap = add(c, &c1, &c2); let l = lt(c, &v0, &cap); chk(c, "cap.covered", |c| c.eqk(&l, &zero));
    let kinds = ins[0].spend.xor(&ins[1].spend.scale(2)); let ew = [&shape[..], &[kw, lo, hi, kinds], &theta[..4], &s.pol, &ins[0].pin, &ins[1].pin].concat(); let e = hchain_in(c, "E", D_E, &[A::W(&ew)]).1;
    let mut cur = e.clone(); for j in (0..LADDER).rev() { let t = [c.ck(j as u64)]; let nx = hk_in(c, "lad", &[A::W(&t), A::W(&cur)]).1; cur = seld(c, &g[j], &nx, &e); } chk(c, "ladder", |c| c.eqd(&cur, &dv(&x[20..])));
    chk(c, "balance.0", |c| c.eqk(&net[0], &zero)); chk(c, "balance.1", |c| c.eqk(&net[1], &zero)); (d, cm) }

/// A signed payment that uses every lookup, on a chain with the tree depths of q, as in the program "bench" of that crate.
pub fn sample(q: &Params) -> (Params, Wit) { let p = Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]);
    let mut r = Rng::new(1); let s = Single::new(r.dg(), 0, TEST, SignMode::C); let pol = s.pol();
    let mut fresh = || { let nk = r.dg(); Coin { note: Note { a: 0, v: 1_000_000, rcm: r.dg(), pk: pk(&nk, &pol) }, nk, pol, ..Default::default() } }; let mut coins = [fresh(), fresh()];
    let mut ch = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>()); for c in &mut coins { c.pos = ch.ar.outs[0].iter().find(|o| o.x == c.note.cm()).unwrap().pos; }
    while ch.lane_c.len() < 7 || ch.anchor().f < ch.lane_c[6].b { let cb = Tx { expiry: ch.tip() as u32 + 1, ..Default::default() }.encode(&p); ch.apply(&Ideal, &Block { txs: vec![cb], ..Default::default() }).unwrap(); }
    let ins: Vec<InW> = coins.iter().flat_map(|c| slots(&ch, c, true, 0, &mut Log::default()).unwrap()).collect();
    let pl = Plan { ins, outs: (0..2).map(|_| (OutW { note: fresh().note, ..Default::default() }, [0; 16])).collect(), memo: vec![0; 82], base: 7, k: 2, theta: coins[0].nk, pol, ctx: ch.anchor(), ..Default::default() };
    let tx = Tx { expiry: p.expiry(ch.tip() / 2 + 1), parts: vec![pl.part(&p)], ..Default::default() }; let w = pl.wit(&p, &tx, 0, s.sign(&pl.msg(&p, &tx))); (p, w) }

/// Payments altered in one place each: every word of the statement, and the witness words that this file reads.
pub fn altered(w: &Wit) -> Vec<Wit> { let mut o = vec![]; let mut put = |f: &dyn Fn(&mut Wit)| { let mut t = w.clone(); f(&mut t); o.push(t) };
    for i in 0..w.x.len() { for d in [1, 2, 4, 8, 32, 1 << 40] { put(&|t| t.x[i] ^= d); } }
    put(&|t| t.lo = t.x[4] + 1); put(&|t| t.hi = t.x[4] - 1); put(&|t| t.theta[0] ^= 1); put(&|t| t.asset ^= 1);
    for k in 0..2 { for q in 0..2 { for d in [1, 1 << 63] { put(&|t| t.link[k].u[q] ^= d); } }
        for d in [1, 1 << 60] { put(&|t| t.outs[k].note.v ^= d); } put(&|t| t.outs[k].note.a ^= 1); put(&|t| t.outs[k].note.rcm[0] ^= 1); }
    for d in [1, 2] { put(&|t| t.outs[1].coord ^= d); for j in 0..LADDER { put(&|t| t.cap[j] ^= d); } } o }
