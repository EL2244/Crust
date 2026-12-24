//! The tower on real proofs of real payments.
use authority::Wallet;
use base::{without, Dg, Z};
use prover::field::F;
use std::sync::OnceLock;
use step::{Cheat, Coins, Object, Registry, System::Real};
use tower::{apps::*, plan::*, pool::*, sample::*, setup::*, trees::*, Kind::*, *};

fn wallet() -> Wallet { Wallet::new(15, values::signature::Scheme::Ap) }
fn world() -> &'static (Layout, Registry, Vec<Payment>) {
    static W: OnceLock<(Layout, Registry, Vec<Payment>)> = OnceLock::new();
    W.get_or_init(|| { let (l, w) = (Layout::sealed(), wallet()); let r = l.registry(w.entries(), Real);
        let p = [sealed(&r, &w, 36, 1), sealed(&r, &w, 2, 2), sealed(&r, &w, 2, 32)].concat(); (l, r, p) })
}
fn pool(pay: &[Payment]) -> Pool<'static> {
    let mut p = Pool::new(&world().1, &world().0); p.jobs = 4;
    for x in pay { for o in x.values.iter().chain([&x.authority]) { assert!(p.receive(o.clone())); } }
    p
}
fn co() -> Coins { Coins::default() }
fn take(p: &mut Pool, b: &[u8], pay: &[Payment]) -> bool { let t = target(pay); p.receive_release(b, &Listing::whole(&t), t.lanes[0].leaves(), &t.authority) }
const FALSE: Dg = [0xbad; 4];

#[test]
fn sizes_and_counts() {
    let (l, r, _) = world();
    let calls = [89_167, 22_390, 70_367, 61_063, 77_693, 43_743, 5_696, 7_985, 7_746, 2_873, 2_873, 1_746];
    for (k, n) in KINDS.into_iter().zip(calls) {
        assert_eq!(r.n[l.id(k)].0.hash, n);
        assert_eq!(r.size(l.id(k)), if k.wide() { 354_787 } else if k.small() { 130_579 } else if k == Seal { 60_019 } else { 70_739 });
    }
}

/// Every kind of step is used, and all histories give a seal for one root.
#[test]
fn histories() {
    let (l, r, pay) = world();
    let (t, mut used) = (target(pay), std::collections::HashSet::new());
    let mut seal = |mut p: Pool| { let s = p.make(&t, Goal::Seal, &co()).unwrap(); assert!(check_seal(r, l, &s.encode(), &t)); used.extend(p.log.iter().map(|x| x.0)); };
    seal(pool(pay));
    let rel = |x: &[Payment], g| pool(x).make(&target(x), Goal::Release(g), &co()).unwrap().encode();
    for parts in [2, 7, 10] {
        let mut p = pool(&[]);
        for (i, x) in pay.chunks(pay.len().div_ceil(parts)).enumerate() { assert!(take(&mut p, &rel(x, 1 + i % 2), x)); }
        seal(p);
    }
    let mut p = pool(pay);
    for x in pay[..36].chunks(6) { let t = target(x); assert!(p.arrive(t.lanes[0].leaves(), &t.authority)); }
    seal(p);
    let mut p = pool(&pay[20..]); assert!(take(&mut p, &rel(&pay[..30], 2), &pay[..30]));
    seal(p);
    let mut p = pool(&pay[..2]); p.make(&target(&pay[..2]), Goal::Release(1), &co()).unwrap(); used.extend(p.log.iter().map(|x| x.0));
    let mut p = pool(&[]); assert!(take(&mut p, &rel(&pay[..9], 1), &pay[..9])); p.make(&target(&pay[1..8]), Goal::Release(2), &co()).unwrap(); used.extend(p.log.iter().map(|x| x.0));
    assert_eq!(used.len(), 12, "{used:?}");
}

/// Altered bytes in an object of each shape, and the tests of start-up.
#[test]
fn tampering_and_start_up() {
    let (l, r, pay) = world();
    let t = target(&pay[..3]);
    let mut p = pool(&pay[..3]);
    let (seal, rel) = (p.make(&t, Goal::Seal, &co()).unwrap(), p.make(&t, Goal::Release(1), &co()).unwrap());
    let mut all: Vec<&Object> = p.objects.iter().collect(); all.extend([&seal, &rel]);
    for o in all {
        let b = o.encode();
        assert!(r.check_bytes(&b, &o.root));
        let step = if r.size(o.id) > 100_000 { 1999 } else { 499 };
        for i in (0..b.len()).step_by(step).chain(0..3) { let mut x = b.clone(); x[i] ^= 1 << (i % 8); assert!(!r.check_bytes(&x, &o.root), "byte {i} of {}", o.id); }
    }
    let v = [&pay[0].values[0], &pay[0].authority, &rel, &seal].map(|o| (o.encode(), o.root));
    assert!(start(r, l, &r.reg, &v) && !start(r, l, &Z, &v));
    // a wallet's registry has the same digest, checks wallet proofs and refuses the rest
    let w = l.load(wallet().entries(), Real, &l.digests(r));
    assert!(w.reg == r.reg && start(&w, l, &r.reg, &v[..2]) && !w.check(&seal) && !w.check(&rel));
    // two registries together, and a repeated key
    let other = l.load(Wallet::new(24, values::signature::Scheme::Ap).entries(), Real, &l.digests(r));
    assert!(keys_distinct(&[(r, l), (&other, l)], &named_keys()) && !keys_distinct(&[(r, l), (&w, l)], &[]));
    assert!(!keys_distinct(&[(r, l)], &class_keys(r, l)[777..778]));
}

/// A matrix that changes after its table was compiled is noticed, for every circuit, the seal's included.
#[test]
fn start_up_reads_every_table() {
    let l = Layout::sealed();
    let mut r = l.registry(wallet().entries(), Real);
    assert!(tables_agree(&r));
    for id in (0..128).filter(|i| r.c[*i].is_some()).collect::<Vec<_>>() {
        let flip = |r: &mut Registry| r.c[id].as_mut().unwrap().top.iter_mut().find(|m| !m.ent.is_empty()).unwrap().ent[0].1 += F::ONE;
        // no accumulator reads the seal's matrices
        flip(&mut r); assert!(!tables_agree(&r) && r.deciders_agree() == (id == 64), "{id}"); flip(&mut r);
    }
}

/// A prover that is forced to run on a false witness makes no object that passes Check.
#[test]
fn forced_steps() {
    let (l, r, pay) = world();
    let force = |k, kids: &[&Object], w: &Choices, ch: Cheat| { let id = l.id(k);
        r.step_with(id, r.least_rank(id, kids), kids, vec![], w, &co(), &Cheat { force: true, ..ch }).is_some_and(|o| r.check(&o)) };
    let none = Choices::default();
    let (p, a) = (&pay[0].values[0], &pay[0].authority);
    let lie = |o: &Object| Object { root: FALSE, ..o.clone() };
    assert!(force(Dr, &[p, a, p, a], &none, Cheat::default()));
    assert!(!force(Dr, &[&lie(p), a, p, a], &none, Cheat::default()) && !force(Dr, &[p, a, p, &lie(a)], &none, Cheat::default()));
    let mut acc = a.clone(); *acc.acc.last_mut().unwrap() ^= 1;
    assert!(!force(Dr, &[p, &acc, p, a], &none, Cheat::default()));
    for ch in [Cheat { value: F::ONE, ..Default::default() }, Cheat { reg: Some(FALSE), ..Default::default() }] { assert!(!force(Dr, &[p, a, p, a], &none, ch)); }
    assert!(!force(Dr, &[p, a, p, a], &Choices { bits: [vec![2], vec![]], ..Default::default() }, Cheat::default()));
    let mut q = pool(&pay[..4]); let t = target(&pay[..4]);
    assert!(q.arrive(t.lanes[0].leaves(), &t.authority));
    let w = q.objects.last().unwrap().clone();
    let half = q.known.open(&w.root).unwrap();
    assert!(force(Wm, &[&w; 8], &Choices { halves: vec![half; 8], ..Default::default() }, Cheat::default()));
    assert!(!force(Wm, &[&w; 8], &Choices { halves: vec![(FALSE, half.1); 8], ..Default::default() }, Cheat::default()));
    let climbs = |v| Choices { climbs: vec![Climb { value: v, stop: vec![1], ..Default::default() }; 2048], ..Default::default() };
    assert!(force(Wc, &[&w; 4], &climbs(w.root), Cheat::default()) && !force(Wc, &[&w; 4], &climbs(FALSE), Cheat::default()));
    assert!(!force(Dn, &[&lie(&w)], &none, Cheat::default()));
    let d = r.step(l.id(Dn), 23, &[&w], &none, &co()).unwrap();
    assert!(!force(Top, &[&d], &none, Cheat { root: Some(FALSE), ..Default::default() }));
    // a release in the seal's slot has the shape of top
    let rel = r.step(l.id(Rel), 26, &[&d], &none, &co()).unwrap();
    assert!(!force(Seal, &[&rel], &none, Cheat::default()));
}

/// With the check deleted from the circuits, the same forced step passes.
#[test]
fn deleted_checks_admit_forgeries() {
    let l = Layout::sealed();
    let run = |name: &'static str, k: Kind, w: &dyn Fn(&Object, (Dg, Dg)) -> Choices| assert!(without(&[name], || {
        base::on(name);
        let r = l.registry(dummy::sealed(), Real);
        let (p, a) = (dummy::value(&r, &l, &[1; 4]), dummy::authority(&r, &l, dummy::null(&r, &l).as_ref(), &[2; 4]));
        let kids: Vec<&Object> = (0..16).map(|i| [&p, &a][i % 2]).collect();
        let x = r.step(l.id(Ws), 22, &kids, &Choices::default(), &co()).unwrap();
        r.step(l.id(k), 23, &vec![&x; k.copies()], &w(&x, (p.root, au(&a.root))), &co()).is_some_and(|o| r.check(&o))
    }), "{name}");
    run("tower.zip.open", Wm, &|_, h| Choices { halves: vec![(FALSE, h.1); 8], ..Default::default() });
    run("tower.climb.reach", Wc, &|_, _| Choices { climbs: vec![Climb { value: FALSE, stop: vec![1], ..Default::default() }; 2048], ..Default::default() });
}

#[test]
fn bind_stops_cancellation() {
    let (l, r, pay) = world();
    let v = bind::experiment(r, l, &pay[0].values[0], &pay[0].authority);
    let tried: Vec<_> = v.iter().filter_map(|x| x.1).collect();
    println!("> {} elements, {} with a slope, {} cancel without Bind, {} with it", v.len(), tried.len(), tried.iter().filter(|x| x[0]).count(), tried.iter().filter(|x| x[1]).count());
    println!("> no slope: {:?}", v.iter().filter(|x| x.1.is_none()).map(|x| x.0).collect::<Vec<_>>());
    assert!(tried.iter().all(|x| x[0] && !x[1]));
}
