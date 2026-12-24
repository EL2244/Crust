//! Regions and the product lane in the standard mode.
use prover::{circuit::*, field::*, hash::*, prove::*, region::*, verify::*};
use std::sync::Arc;
mod sample;
use sample::*;

fn build(m: Mode, s: &Shape, r: &Arc<Region>) -> (Witness, Option<Circuit>) {
    let mut c = Cx::new(m, s); let k = c.region(r, &words(r, 4)); let mut a = c.hw(tweak(T_APP, 0, 0, 0), &k[1..9]);
    for _ in 0..60 { a = c.hw(tweak(T_APP, 0, 0, 1), &a); } for i in 0..4 { c.public(1 + i, &a[i]); } assert!(c.ok); c.finish()
}
const SHAPES: [&str; 3] = ["8,52,1,1,8,1,64,6,6,46,2,4,4,25,2@9", "8,52,1,0,0,1,64,6,6,46,2,4,4,25,2@9", "9,52,1,1,8,1,128,6,7,46,2,4,8,8,2/4,200,2@9"];

#[test] fn honest_proofs_verify_and_altered_ones_fail() { for sh in SHAPES { for lane in [false, true] {
    let s = Shape::parse(sh); let r = sample(&s, lane); let ci = build(Mode::Setup, &s, &r).1.unwrap(); let w = build(Mode::Witness, &s, &r).0; let x = w.x;
    let p = prove(&ci, &ci.vk, w, &[1; 4], false).unwrap(); assert!(verify(&ci, &x, &p).0);
    for i in (0..p.len()).step_by(13) { let mut q = p.clone(); q[i] ^= 4; assert!(!verify(&ci, &x, &q).0, "{sh} word {i}"); }
    for (i, q) in r.pos.iter().enumerate().step_by(97) { for rows in [false, true] { let mut w = build(Mode::Witness, &s, &r).0;
        if rows { let k = r.rpos[i % r.rows.len()] as usize; w.rab[k].0 ^= 1 << (i % 64); } else { w.w[(*q as usize >> 8) * s.stride() + (*q as usize & 255)] ^= !0; }
        assert!(!prove_dbg(&ci, &ci.vk, w, &[2; 4], false, &mut Dbg { force: true, ..Default::default() }).is_some_and(|p| verify(&ci, &x, &p).0), "{sh} place {i}"); } } } } }

#[test] fn false_hints_fail() { let s = Shape::parse(SHAPES[0]); let r = sample(&s, true); let ci = build(Mode::Setup, &s, &r).1.unwrap(); let w = build(Mode::Witness, &s, &r).0; let x = w.x;
    let p = prove(&ci, &ci.vk, w, &[1; 4], false).unwrap();
    for i in 0..4 { let mut c = Cx::native(); match i { 1 => c.hint = F::ONE, 2 => c.hint3 = F::ONE, 3 => c.hint4 = F::ONE, _ => () }
        let (k, xs) = (c.cd(&ci.vk), std::array::from_fn(|i| c.ck(x[i + 1]))); verify_in(&mut c, &ci, k, &xs, &p); assert_eq!(c.ok, i == 0); } }

/// The verifier of a proof with both lanes, as a circuit.
#[test] fn verifier_in_a_circuit() { let s = Shape::parse(SHAPES[0]); let r = sample(&s, true); let ci = build(Mode::Setup, &s, &r).1.unwrap(); let w = build(Mode::Witness, &s, &r).0; let x = w.x;
    let p = prove(&ci, &ci.vk, w, &[1; 4], false).unwrap(); let up = Shape::parse("12,52,1,0,0,1,512,6,12,8,0,5,8,4,0@11");
    let run = |m: Mode, p: &[u64]| { let mut c = Cx::new(m, &up); let (k, xs) = (c.cd(&ci.vk), std::array::from_fn(|i| c.ck(x[i + 1]))); verify_in(&mut c, &ci, k, &xs, p); c.finish() };
    let parent = run(Mode::Setup, &[]).1.unwrap(); let w = run(Mode::Witness, &p).0; assert!(w.ok); let y = w.x;
    assert!(verify(&parent, &y, &prove(&parent, &parent.vk, w, &[3; 4], false).unwrap()).0); }

/// The folding prover for M2 against the table's value, computed by the compiled evaluators and entry by entry.
#[test] fn second_table() { use prover::second::*; for (sh, lane) in [(SHAPES[0], true), (SHAPES[0], false), (SHAPES[2], true)] { let r = sample(&Shape::parse(sh), lane); let n = vars(&r);
    let rnd = |i: u64, n: usize| -> Vec<F> { prg(&[i; 4], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() };
    let p = rnd(1, n); assert!(value(&r, &p) == value_by_entries(&r, &p) && value(&r, &p) == value_from_text(&r, &p));
    let mut cl = vec![Weight::at(&r, &p), Weight::at(&r, &rnd(2, n)), Weight::at(&r, &rnd(3, n))];
    (cl[1].lr, cl[1].lc, cl[2].lc) = (rnd(4, 64), rnd(5, 64), rnd(6, 64)); cl[1].sel[3] = F::ZERO; cl[2].sel = [F::ZERO, F::ZERO, F::ZERO, F::ONE];
    let (mu, sh, x) = (rnd(7, 3), Shared::default(), rnd(8, n + 3)); let mut pv = Prover::new(&r, &sh, cl.clone(), &mu); let mut t = pv.sum();
    for x in &x { let m = pv.msg(); t = m[0] + *x * (t + m[1] + *x * m[1]); pv.bind(*x); }
    let (at, e) = (Weight::at(&r, &x), |a: &[F], b: &[F]| a.iter().zip(b).fold(F::ONE, |s, (a, b)| s * (F::ONE + *a + *b)));
    let u = cl.iter().zip(&mu).fold(F::ZERO, |s, (w, m)| s + *m * dot(&w.lr, &at.lr) * dot(&w.lc, &at.lc) * e(&w.row, &at.row) * e(&w.blk, &at.blk) * e(&w.word, &at.word) * dot(&w.sel, &at.sel));
    assert!(pv.value() == value(&r, &x) && t == u * pv.value() * e(&x[n..], &[F::ZERO; 3])); } }
