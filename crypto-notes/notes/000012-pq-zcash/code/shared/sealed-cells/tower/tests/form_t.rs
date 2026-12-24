//! Form T of the standard-parts design on real proofs, with three checks of ML-DSA-87 in each authority proof.
use base::{failed, without, Dg};
use prover::field::F;
use std::sync::OnceLock;
use step::{fold, Cheat, Coins, Object, Registry, System::Real};
use tower::{apps::*, plan::*, pool::*, sample::*, setup::*, trees::*, Kind::*, *};

fn world() -> &'static (Layout, Registry, Vec<Payment>) {
    static W: OnceLock<(Layout, Registry, Vec<Payment>)> = OnceLock::new();
    W.get_or_init(|| { let (w, s) = standard_wallet(dummy::P_UNPINNED, 3, mldsa::SHAPES[2]); let l = Layout::standard(UNPINNED); let r = l.registry(w, Real);
        let p = [standard(&r, &s, 18, 1), standard(&r, &s, 2, 32)].concat(); (l, r, p) })
}
fn pool(pay: &[Payment]) -> Pool<'static> {
    let mut p = Pool::new(&world().1, &world().0); p.jobs = 4;
    for x in pay { for o in x.values.iter().chain([&x.authority]) { assert!(p.receive(o.clone())); } }
    p
}
fn co() -> Coins { Coins::default() }
const FALSE: Dg = [0xbad; 4];

#[test]
fn sizes_and_counts() {
    let (l, r, _) = world();
    assert_eq!([Wx, Rel, Top, Seal].map(|k| r.n[l.id(k)].0.hash), [109_353, 3_278, 3_278, 2_030]);
    assert_eq!([l.p, l.a, l.id(Rel), l.id(Seal)].map(|i| r.size(i)), [49_171, 93_883, 85_323, 71_067]);
}

#[test]
fn histories_tampering_and_start_up() {
    let (l, r, pay) = world();
    let t = target(pay);
    let seal = |mut p: Pool| { let s = p.make(&t, Goal::Seal, &co()).unwrap(); assert!(check_seal(r, l, &s.encode(), &t)); s };
    let s = seal(pool(pay));
    let rel = |x: &[Payment], g| pool(x).make(&target(x), Goal::Release(g), &co()).unwrap().encode();
    for parts in [3, 7, 10] {
        let mut p = pool(&[]);
        for (i, x) in pay.chunks(pay.len().div_ceil(parts)).enumerate() { let t = target(x);
            assert!(p.receive_release(&rel(x, 1 + i % 2), &Listing::whole(&t), t.lanes[0].leaves(), &t.authority)); }
        seal(p);
    }
    let mut p = pool(pay);
    for x in pay[..18].chunks(3) { let t = target(x); assert!(p.arrive(t.lanes[0].leaves(), &t.authority)); }
    seal(p);
    let b = s.encode();
    for i in (0..b.len()).step_by(251).chain(1340..1380) { let mut x = b.clone(); x[i] ^= 1 << (i % 8); assert!(!check_seal(r, l, &x, &t), "byte {i}"); }
    let v = [&pay[0].values[0], &pay[0].authority, &s].map(|o| (o.encode(), o.root));
    assert!(start(r, l, &r.reg, &v));
    let (base, w) = design("sealed");
    assert!(keys_distinct(&[(r, l), (&base.registry(w, Real), &base)], &named_keys()));
}

/// A false claim is moved into the second value and proved up to the seal. The proof verifies, and only the evaluation of y2 refuses it.
#[test]
fn a_false_claim_in_the_second_value() {
    let (l, r, pay) = world();
    let (p, a, none) = (&pay[0].values[0], &pay[0].authority, Choices::default());
    let t = target(&pay[..1]);
    for first in [Cheat { value: F::ONE, ..Default::default() }, Cheat { trade: Some(1), ..Default::default() }, Cheat { trade: Some(2), ..Default::default() }] {
        let go = |k, rank, kids: &[&Object], ch: Cheat| r.step_with(l.id(k), rank, kids, vec![], &none, &co(), &Cheat { force: true, solve: true, ..ch }).unwrap();
        let d = go(Dr, l.inner.0, &[p, a, p, a], first);
        let seal = go(Seal, l.seal(), &[&go(Top, l.top(), &[&d], Cheat::default())], Cheat::default());
        failed();
        assert!(r.verify(&seal) && !check_seal(r, l, &seal.encode(), &t));
        assert_eq!(failed(), ["check.decide.second"]);
        assert!(seal.root == t.root() && fold::decide_first(&r.c, r.format[seal.id].unwrap(), &seal.acc));
    }
}

#[test]
fn forced_steps() {
    let (l, r, pay) = world();
    let (p, a, none) = (&pay[0].values[0], &pay[0].authority, Choices::default());
    let force = |kids: &[&Object]| r.step_with(l.id(Dr), 1, kids, vec![], &none, &co(), &Cheat { force: true, ..Default::default() }).is_some_and(|o| r.check(&o));
    assert!(force(&[p, a, p, a]) && !force(&[p, &Object { root: FALSE, ..a.clone() }, p, a]) && !force(&[&Object { root: FALSE, ..p.clone() }, a, p, a]));
    for i in (0..a.proof.len()).step_by(1500) { let mut b = a.clone(); b.proof[i] ^= 1; assert!(!force(&[p, a, p, &b]) && !pool(&[]).receive(b)); }
}

/// Set-up refuses a Bind that omits the region's elements, and a third wallet circuit.
#[test]
fn set_up_assertions() {
    let wallet = || standard_wallet(dummy::P_UNPINNED, 3, mldsa::SHAPES[2]).0;
    let fails = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).err().map(|e| *e.downcast::<&str>().unwrap());
    let l = Layout::standard(UNPINNED);
    let stored: Vec<_> = l.digests(&world().1).into_iter().filter(|x| x.0 != l.id(Dr)).collect();
    assert_eq!(fails(&|| { l.load(wallet(), Real, &stored); }), None);
    assert_eq!(fails(&|| without(&["step.bind.region"], || { l.load(wallet(), Real, &stored); })), Some("Bind omits an element of the region's claims"));
    let third = step::Entry::new(7, "third", dummy::J, (0, 0), &[], 1, 3, Zip);
    assert_eq!(fails(&|| { l.load([wallet(), vec![third.clone()]].concat(), Real, &[&stored[..], &[(7, FALSE)]].concat()); }), Some("two flat wallet circuits"));
}

/// Start-up notices a fault in the region's tables, and a region other than the stored one.
#[test]
fn start_up_reads_the_region() {
    let l = Layout::standard(UNPINNED);
    let stored = l.digests(&world().1);
    let run = |fault: fn(&mut prover::region::Region)| {
        let mut r = l.load(standard_wallet(dummy::P_UNPINNED, 3, mldsa::SHAPES[2]).0, Real, &stored);
        let q = r.c[l.a].as_mut().unwrap().reg.as_mut().unwrap();
        let mut x = (**q).clone(); fault(&mut x); *q = x.into();
        failed();
        (start(&r, &l, &r.reg, &[]), failed())
    };
    assert_eq!(run(|_| ()), (true, vec![]));
    assert_eq!(run(|q| q.pl.units[0].rows[3] = [0; 3]), (false, vec!["start.tables"]));
    assert_eq!(run(|q| q.rows[3] = [0; 3]), (false, vec!["start.region"]));
}

#[test]
fn bind_stops_cancellation() {
    let (l, r, pay) = world();
    let v = bind::experiment(r, l, &pay[0].values[0], &pay[0].authority);
    for (name, part) in [("the first 150", v.iter().filter(|x| x.0 < 150).collect::<Vec<_>>()), ("the region's 34", v.iter().filter(|x| x.0 >= 150).collect())] {
        let tried: Vec<_> = part.iter().filter_map(|x| x.1).collect();
        println!("> form T, {name}: {} elements, {} with a slope, {} cancel without Bind, {} with it", part.len(), tried.len(), tried.iter().filter(|x| x[0]).count(), tried.iter().filter(|x| x[1]).count());
        assert!(tried.iter().all(|x| x[0] && !x[1]));
    }
}
