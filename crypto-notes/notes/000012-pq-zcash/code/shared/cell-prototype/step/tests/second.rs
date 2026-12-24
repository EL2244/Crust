//! Registries with a region: the accumulator's second value.
use base::{failed, hk_in, without, A::W, Z};
use prover::{circuit::*, field::F};
use std::any::Any;
use step::*;
#[path = "../../prover/tests/sample/mod.rs"] mod sample;

// small insecure shapes
const A: &str = "8,52,1,1,8,1,64,6,6,20,0,4,4,8,0@1"; const P: &str = "8,25,1,1,8,1,200,5,9,8,0,3,8,4,0@2";
const M: &str = "11,52,1,0,0,1,192,6,11,8,0,5,7,4,0@3"; const B: &str = "12,64,1,0,0,1,192,6,10,8,0,5,6,4,0@4";
const H: &str = "11,53,1,1,8,1,192,6,11,8,0,5,7,4,0@5"; const WD: &str = "13,106,1,0,0,1,48,7,10,19,0,4,7,12,0,4,5,6,0@6";
fn join(c: &mut Cx, r: &[Dv], _: Option<&dyn Any>) -> Dv { let mut v = r.to_vec(); while v.len() > 1 { v = v.chunks(2).map(|p| hk_in(c, "st", &[W(&p[0]), W(&p[1])]).1).collect(); } v.pop().unwrap() }
fn with_region(id: usize, shape: &str, band: (u64, u64), kids: &[usize], ib: Option<usize>, lane: bool) -> Entry {
    let q = sample::sample(&Shape::parse(shape), lane); let r = q.clone();
    let app = move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| { let k = c.region(&r, &sample::words(&r, w.map_or(0, |w| *w.downcast_ref::<u64>().unwrap()))); hk_in(c, "st", &[W(&k[1..9])]).1 };
    let mut e = Entry::new(id, "a", shape, band, kids, 1, 0, app); (e.ib, e.padded, e.trapdoor, e.region) = (ib, false, false, Some(q)); e }
fn params() -> Params { Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "test" } }
/// Two flat circuits, one with a region, under narrow, wide and hiding steps.
fn tower(lane: bool) -> Registry {
    let mut p = Entry::new(1, "p", P, (0, 0), &[], 1, 0, |c: &mut Cx, _: &[Dv], _: Option<&dyn Any>| c.cd(&Z)); (p.ib, p.padded, p.trapdoor) = (None, false, false);
    let slots = vec![Slot::of(&[1]), Slot { ids: vec![2], bind: true, ..Default::default() }];
    let (mut n, mut w) = (Entry::new(3, "n", B, (1, 9), &[], 1, 3, join), Entry::new(4, "w", WD, (1, 9), &[], 4, 3, join).shared(400)); (n.slots, w.slots) = (slots.clone(), slots);
    let t = vec![p, with_region(2, A, (0, 0), &[], None, lane), n, w, Entry::new(5, "m", B, (1, 9), &[3, 5, 6], 2, 3, join), Entry::new(6, "d", B, (1, 9), &[4], 1, 3, join), Entry::new(8, "top", H, (10, 10), &[3, 5, 6], 1, 4, join)];
    Registry::new(params(), t) }
fn go(r: &Registry, id: usize, rank: u64, k: &[&Object], ch: Cheat) -> Option<Object> { r.step_with(id, rank, k, vec![], &7u64, &Coins::default(), &ch) }
fn honest(r: &Registry, id: usize, rank: u64, k: &[&Object]) -> Object { go(r, id, rank, k, Cheat::default()).unwrap() }

#[test] fn towers_over_a_region() { for lane in [false, true] { let r = tower(lane); let (p, a) = (honest(&r, 1, 0, &[]), honest(&r, 2, 0, &[]));
    let (n, w) = (honest(&r, 3, 1, &[&p, &a]), honest(&r, 4, 1, &[&p, &a].repeat(4))); let d = honest(&r, 6, 2, &[&w]); let m = honest(&r, 5, 3, &[&n, &d]); let t = honest(&r, 8, 10, &[&m]);
    for o in [&p, &a, &n, &w, &d, &m, &t] { assert!(r.check_bytes(&o.encode(), &o.root) && o.encode().len() == r.size(o.id));
        if let Some(f) = r.format[o.id] { assert!(f.n2 > 0 && fold::decide(&r.c, f, r.dense(o.id))); let mut q = o.clone(); *q.acc.last_mut().unwrap() ^= 1; assert!(!r.check(&q)); } } } }

/// A plain step with a region, a child and an accumulator, in a format whose second table has more variables than the first.
#[test] fn second_table_is_the_longer() { let leaf = |c: &mut Cx, _: &[Dv], _: Option<&dyn Any>| c.cd(&Z);
    let r = Registry::new(params(), vec![Entry::new(1, "null", H, (0, 0), &[], 1, 2, leaf), with_region(2, M, (1, 9), &[1, 3], Some(2), true), Entry::new(3, "wrap", H, (1, 9), &[2], 1, 2, join)]);
    let f = r.format[2].unwrap(); assert!(f.n2 > f.n1(), "{f:?}");
    let mut o = honest(&r, 1, 0, &[]); for k in 1..5 { o = honest(&r, 3 - k % 2, k as u64, &[&o]); assert!(r.check(&o)); } }

/// A false hint of any kind can be moved into the second value, and only its evaluation refuses the result.
#[test] fn false_claims_move_into_the_second_value() { for which in 0..3 {
    let run = || { let r = tower(true); let (p, a) = (honest(&r, 1, 0, &[]), honest(&r, 2, 0, &[]));
        // a child that is accepted only with a false hint: the prover of n shifts one hint and another in step, so that the child's verifier still accepts
        let mut ch = Cheat { force: true, solve: true, ..Default::default() }; if which == 0 { ch.value = F::ONE } else { ch.trade = Some(which) }
        let n = go(&r, 3, 1, &[&p, &a], ch).unwrap(); let t = go(&r, 8, 10, &[&n], Cheat { force: true, solve: true, ..Default::default() }).unwrap(); (r.verify(&t), r.check(&t)) };
    assert_eq!(run(), (true, false)); assert_eq!(failed(), ["check.decide.second"]); assert_eq!(without(&["check.decide.second"], run), (true, true)); } }

/// The same false hints with both values true: the last equation of the fold refuses them.
#[test] fn false_claims_fail_the_last_equation() { for which in 1..3 {
    let run = || { let r = tower(true); let (p, a) = (honest(&r, 1, 0, &[]), honest(&r, 2, 0, &[])); r.check(&go(&r, 3, 1, &[&p, &a], Cheat { force: true, trade: Some(which), ..Default::default() }).unwrap()) };
    assert!(!run() && without(&["step.fold.value"], run)); } }
