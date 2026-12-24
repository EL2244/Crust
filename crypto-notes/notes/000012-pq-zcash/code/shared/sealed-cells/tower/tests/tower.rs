//! Histories of merging, cuts and attacks on the tower's applications and slots, with relations checked directly.
use base::{failed, set_hints, without, Dg, Rng, Z};
use prover::field::{kinv, kmul};
use step::{Coins, Object, Registry, System};
use tower::{apps::*, plan::*, pool::*, sample::*, trees::*, Kind::*, *};

fn layouts() -> [(Layout, Registry); 2] {
    let (a, b) = (Layout::sealed(), Layout::standard(UNPINNED));
    let (x, y) = (a.registry(dummy::sealed(), System::StandIn), b.registry(dummy::standard(dummy::P_UNPINNED, dummy::AU), System::StandIn));
    [(a, x), (b, y)]
}
fn payments(r: &Registry, l: &Layout, g: &mut Rng, n: usize, c: impl Fn(usize) -> usize) -> Vec<Payment> {
    let null = dummy::null(r, l);
    (0..n).map(|i| Payment { txid: g.dg(), values: (0..c(i)).map(|_| dummy::value(r, l, &g.dg())).collect(), authority: dummy::authority(r, l, null.as_ref(), &g.dg()) }).collect()
}
fn pool<'a>(r: &'a Registry, l: &'a Layout, pay: &[Payment]) -> Pool<'a> {
    let mut p = Pool::new(r, l);
    for x in pay { for o in x.values.iter().chain([&x.authority]) { assert!(p.receive(o.clone())); } }
    p
}
fn release(r: &Registry, l: &Layout, pay: &[Payment], grade: usize) -> Vec<u8> { pool(r, l, pay).make(&target(pay), Goal::Release(grade), &co()).unwrap().encode() }
fn take(p: &mut Pool, b: &[u8], pay: &[Payment]) -> bool { let t = target(pay); p.receive_release(b, &Listing::whole(&t), t.lanes[0].leaves(), &t.authority) }
fn co() -> Coins { Coins::default() }
fn sealed(p: &mut Pool, pay: &[Payment]) { let t = target(pay); let s = p.make(&t, Goal::Seal, &co()).unwrap(); assert!(check_seal(p.r, p.l, &s.encode(), &t)); }

#[test]
fn every_list_seals_from_single_proofs() { for (l, r) in &layouts() {
    let pay = payments(r, l, &mut Rng::new(1), 300, |i| [1, 1, 2, 32, 3, 1, 7][i % 7]);
    let mut p = pool(r, l, &pay);
    for n in (1..70).chain([100, 129, 257, 300]) { sealed(&mut p, &pay[..n]); p.forget(|o| l.kind(o.id).is_some()); }
} }

#[test]
fn histories_give_one_root() { for (l, r) in &layouts() {
    let mut g = Rng::new(2);
    let pay = payments(r, l, &mut g, 200, |i| 1 + i % 3);
    for trial in 0..40 {
        // a random wanted set; random arrivals and releases, some of them cut, cover it together with some single proofs
        let most = 1 + g.below(200) as usize;
        let want: Vec<Payment> = pay.iter().filter(|_| g.below(4) > 0).take(most).cloned().collect();
        let mut p = Pool::new(r, l);
        let mut at = 0;
        while at < pay.len() {
            let run = &pay[at..pay.len().min(at + 1 + g.below(40) as usize)]; at += run.len();
            let t = target(run);
            match g.below(4) {
                0 => assert!(take(&mut p, &release(r, l, run, 1 + trial % 2), run)),
                1 => { // cut away all that is not wanted, and one wanted leaf, which the planner restores
                    let wanted = target(&want);
                    let keep = |lane: usize, i: usize| i > 0 && wanted.lanes[lane].leaves().contains(&t.lanes[lane].leaves()[i]);
                    let list = Listing::decode(&Listing::cut(&t, |lane, i| keep(lane, i) || i == 1).encode()).unwrap();
                    let kept = |lane: usize, x: &[Dg]| x.iter().enumerate().filter(|(i, _)| keep(lane, *i) || *i == 1).map(|x| *x.1).collect::<Vec<_>>();
                    assert!(p.receive_release(&release(r, l, run, 1), &list, &kept(0, t.lanes[0].leaves()), &kept(1, &t.authority)));
                }
                k => { for x in run { for o in x.values.iter().chain([&x.authority]) { assert!(p.receive(o.clone())); } }
                    if k == 2 { let v = t.lanes[0].leaves(); assert!(p.arrive(&v[..v.len().min(32)], &t.authority[..run.len().min(32)])); } }
            }
        }
        sealed(&mut p, &want);
        sealed(&mut p, &want[want.len() / 2..]);
    }
} }

#[test]
fn ranks_limit_what_merges() { for (l, r) in &layouts() {
    let pay = payments(r, l, &mut Rng::new(3), 40, |_| 1);
    for (have, want, ok) in [(1, 1, false), (1, 2, true), (2, 2, false)] {
        let mut p = Pool::new(r, l);
        assert!(take(&mut p, &release(r, l, &pay, have), &pay));
        assert_eq!(p.make(&target(&pay[1..]), Goal::Release(want), &co()).is_some(), ok);
    }
    // the same list released at both grades, the higher one first
    let mut p = Pool::new(r, l);
    for grade in [2, 1] { assert!(take(&mut p, &release(r, l, &pay, grade), &pay)); }
    assert!(p.make(&target(&pay[1..]), Goal::Release(2), &co()).is_some());
    let mut p = pool(r, l, &pay[1..]);
    assert!(p.plan(&target(&pay), Goal::Seal).is_none(), "a missing proof");
    assert!(pool(r, l, &pay).plan(&Target::new(vec![pay[0].values[0].root; 1025], vec![pay[0].authority.root]), Goal::Release(1)).is_none());
} }

#[test]
fn a_seal_covers_its_list_only() { for (l, r) in &layouts() {
    let pay = payments(r, l, &mut Rng::new(4), 9, |i| 1 + i % 2);
    let t = target(&pay);
    let s = pool(r, l, &pay).make(&t, Goal::Seal, &co()).unwrap().encode();
    let (mut v, mut a) = (t.lanes[0].leaves().to_vec(), t.authority.clone());
    assert!(!check_seal(r, l, &s, &target(&pay[1..])) && !check_seal(r, l, &s[1..], &t));
    v.swap(0, 1); assert!(!check_seal(r, l, &s, &Target::new(v.clone(), a.clone())));
    v.swap(0, 1); a.swap(0, 1); assert!(!check_seal(r, l, &s, &Target::new(v, a)));
} }

/// The attack is refused, and wins once the named checks are deleted.
fn attack(names: &[&'static str], f: impl Fn(&Registry, &Layout) -> bool) {
    for (l, r) in &layouts() {
        assert!(!f(r, l), "accepted: {names:?}"); failed();
        assert!(without(names, || f(r, l)), "refused without {names:?}: {:?}", failed());
        set_hints(vec![]);
    }
}
const FALSE: Dg = [0xbad; 4];
/// Roots of children whose lanes hold one fact each, with their openings.
fn roots(n: usize, k: &mut Known) -> Vec<Dg> { let mut g = Rng::new(5); (0..n).map(|_| { let (a, b) = (g.dg(), g.dg()); k.join(&a, &b) }).collect() }
/// An honest Canon step that exports sn(t, Z) for t the first child's value fact.
fn canon(kind: Kind) -> (Vec<Dg>, Choices, Dg) {
    let mut k = Known::default();
    let (r, n) = (roots(kind.copies(), &mut k), kind.canon().0);
    let bits = [packing(r.len(), r.len()), packing(n, 1)];
    let u = k.tree(&r, &bits[0]);
    let s = Step { kind, rank: 0, kids: vec![], root: Z, bits, values: vec![k.open(&r[0]).unwrap().0; n], lone: true };
    let w = choices(&s, &r, &k);
    (r, w, u)
}
/// x with sum x_i = 1 and sum x_i p_i = u, word by word, over GF(2^64)
fn combination(p: &[Dg], u: &Dg) -> Vec<u64> {
    let mut m: Vec<Vec<u64>> = (0..5).map(|e| (0..5).map(|i| if e == 4 { 1 } else { p[i][e] }).chain([if e == 4 { 1 } else { u[e] }]).collect()).collect();
    for c in 0..5 {
        let r = (c..5).find(|r| m[*r][c] != 0).unwrap(); m.swap(c, r);
        let i = kinv(m[c][c]); m[c] = m[c].iter().map(|x| kmul(*x, i)).collect();
        for r in 0..5 { if r != c { let f = m[r][c]; m[r] = m[r].iter().zip(&m[c]).map(|(a, b)| a ^ kmul(f, *b)).collect(); } }
    }
    m.iter().map(|r| r[5]).collect()
}

#[test]
fn attacks_on_applications() {
    for kind in [Wc, Wa, Da] {
        let exports = |r: &Registry, l: &Layout, roots: &[Dg], w: &Choices, v: &Dg| r.apply(l.id(kind), roots, w) == Some(sn(v, &Z));
        let (roots, honest, u) = canon(kind);
        for (l, r) in &layouts() { assert!(exports(r, l, &roots, &honest, &honest.climbs[0].value)); }
        let lie = |f: &dyn Fn(&mut Climb)| { let mut w = honest.clone(); w.climbs[0].value = FALSE; f(&mut w.climbs[0]); w };
        attack(&["tower.climb.reach"], |r, l| exports(r, l, &roots, &lie(&|_| ()), &FALSE));
        // a side word that is no bit ties the value to neither input of the node
        let first = [honest.climbs[0].value, honest.climbs[0].path[0].1];
        attack(&["tower.climb.side"], |r, l| exports(r, l, &roots, &lie(&|c| { c.path[0].0 = no_side(); c.raw = Some(first) }), &FALSE));
        // weights that are not one-hot combine five points of a false climb into u
        let mut points = vec![FALSE]; for _ in 0..4 { points.push(sn(points.last().unwrap(), &Z)); }
        attack(&["tower.climb.stop.one"], |r, l| exports(r, l, &roots, &lie(&|c| { c.path = vec![]; c.stop = combination(&points, &u) }), &FALSE));
        let scaled = u.map(|x| kmul(x, kinv(7)));
        attack(&["tower.climb.stop.some"], |r, l| exports(r, l, &roots, &lie(&|c| { c.value = scaled; c.stop = vec![7] }), &scaled));
        attack(&["tower.canon.u"], |r, l| { set_hints(vec![("tower.canon.u", FALSE.to_vec())]);
            let mut w = honest.clone(); w.climbs.iter_mut().for_each(|c| *c = Climb { value: FALSE, stop: vec![1], ..Default::default() }); exports(r, l, &roots, &w, &FALSE) });
        // a selector that is no bit exports a digest that is neither choice
        let t = honest.climbs[0].value;
        attack(&["tower.canon.lone"], |r, l| { let mut w = honest.clone(); w.lone = 2; r.apply(l.id(kind), &roots, &w).is_some_and(|x| x != t && x != sn(&t, &Z)) });
        attack(&["tower.tree.bit"], |r, l| { let mut w = honest.clone(); w.bits[1][0] = 2; r.apply(l.id(kind), &roots, &w).is_some() });
    }
    let mut k = Known::default();
    let kids = roots(8, &mut k);
    attack(&["tower.zip.open"], |r, l| { let mut w = Choices { halves: kids.iter().map(|x| k.open(x).unwrap()).collect(), ..Default::default() };
        w.halves[0].0 = FALSE; r.apply(l.id(Wm), &kids, &w).is_some() });
    attack(&["tower.tree.bit"], |r, l| r.apply(l.id(Wp), &vec![FALSE; 64], &Choices { bits: [vec![2], vec![]], ..Default::default() }).is_some());
}

/// An authority proof whose root holds a value fact: without the wrap, a Canon step lifts the fact into the value lane.
#[test]
fn a_value_fact_inside_an_authority_root() {
    attack(&["tower.au"], |r, l| {
        let (null, mut k) = (dummy::null(r, l), Known::default());
        let y = k.join(&FALSE, &Z);
        let (p, a) = (dummy::value(r, l, &[1; 4]), dummy::authority(r, l, null.as_ref(), &y));
        let kids: Vec<&Object> = (0..16).map(|i| if i % 2 == 0 { &p } else { &a }).collect();
        let w = r.step(l.id(Ws), l.inner.0, &kids, &Choices::default(), &co()).unwrap();
        k.join(&p.root, &y);
        k.under(&w.root, 22).contains_key(&FALSE)
    });
}

#[test]
fn attacks_on_slots_and_receipt() {
    let one = |r: &Registry, l: &Layout| { let pay = payments(r, l, &mut Rng::new(6), 2, |_| 1); let mut p = pool(r, l, &pay);
        let rel = p.make(&target(&pay), Goal::Release(1), &co()).unwrap(); (pay, p.objects.pop().unwrap(), rel) };
    let none = Choices::default();
    // ranks: a child at its parent's rank, a step outside its band, a release offered to the seal's slot
    attack(&["step.child.rank"], |r, l| { let (pay, ..) = one(r, l); let (p, a) = (&pay[0].values[0], &pay[0].authority);
        let d = r.step(l.id(Dr), l.grades[0], &[p, a, p, a], &none, &co()).unwrap(); r.step(l.id(Rel), l.grades[0], &[&d], &none, &co()).is_some() });
    attack(&["step.band"], |r, l| { let (_, d, _) = one(r, l); r.step(l.id(Top), l.top() - 1, &[&d], &none, &co()).is_some() });
    attack(&["pool.check"], |r, l| { let (pay, ..) = one(r, l); let mut o = pay[0].values[0].clone(); o.root = FALSE; Pool::new(r, l).receive(o) });
    attack(&["pool.wallet"], |r, l| { let (_, d, _) = one(r, l); Pool::new(r, l).receive(d) });
    attack(&["release.id"], |r, l| { let (pay, d, _) = one(r, l); take(&mut Pool::new(r, l), &d.encode(), &pay) });
    attack(&["seal.id"], |r, l| { let (pay, _, rel) = one(r, l); check_seal(r, l, &rel.encode(), &target(&pay)) });
    attack(&["release.used"], |r, l| { let (pay, _, rel) = one(r, l); let t = target(&pay);
        Pool::new(r, l).receive_release(&rel.encode(), &Listing::whole(&t), &[t.lanes[0].leaves(), &[FALSE]].concat(), &t.authority) });
    attack(&["release.lanes"], |_, _| Listing { len: [1025, 0], cuts: vec![] }.root([&vec![FALSE; 1025], &[]], &mut Known::default()).is_some());
    for (l, r) in &layouts() {
        let (pay, d, rel) = one(r, l); let (p, a) = (&pay[0].values[0], &pay[0].authority);
        for (k, kids) in [(Seal, vec![&rel]), (Seal, vec![&d]), (Dn, vec![&d]), (Dr, vec![a, p, a, p]), (Dr, vec![p, p, p, p]), (Wm, vec![&rel; 8]), (Wa, vec![&d; 8])] {
            assert!(r.step(l.id(k), r.least_rank(l.id(k), &kids), &kids, &none, &co()).is_none());
        }
    }
}
/// An authority proof below the rank of release, such as a party's part.
#[test]
fn a_part_is_no_authority_proof() {
    let [(l, r), _] = layouts();
    let run = || { let (p, n) = (dummy::value(&r, &l, &[1; 4]), dummy::null(&r, &l).unwrap());
        let a = r.step(l.a, 12, &[&n], &FALSE, &co()).unwrap(); r.step(l.id(Dr), l.inner.0, &[&p, &a, &p, &a], &Choices::default(), &co()).is_some() };
    assert!(!run() && without(&["step.child.exact"], run));
}
/// A seal over an empty lane.
#[test]
fn no_seal_is_empty() {
    attack(&["seal.nonempty"], |r, l| { let p = dummy::value(r, l, &[1; 4]); let t = Target::new(vec![p.root], vec![]);
        let mut pool = Pool::new(r, l); pool.receive(p); check_seal(r, l, &pool.make(&t, Goal::Seal, &co()).unwrap().encode(), &t) });
}
