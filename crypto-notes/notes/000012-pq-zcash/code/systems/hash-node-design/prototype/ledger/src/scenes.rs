//! Everything that the prototype mines (Appendix C), as one run.
use crate::{body::*, pool::*, prove::*, world::*, *};
use delivery::Dk;

/// After each block the wallets' notes must add up to the pool's balance. big adds the bundle of 60 cells and the session of eight co-payers.
pub fn run<K: Dk>(w: &mut World<K>, big: bool, mut report: impl FnMut(&str, &World<K>)) {
    let u: Vec<usize> = (0..15).map(|i| w.user(1 + (i == 0) as u64)).collect(); let (two, seven) = (w.share(1, 2, &u[..3]), w.share(1, 7, &u)); w.filler = 20;
    let mut m: Vec<(usize, usize, u64)> = (0..9).flat_map(|i| [(i, 0, 50_000), (i, 0, 40_000), (i, 0, 30_000)]).collect(); m.extend([(0, 1, 20_000), (0, two, 9_000), (0, seven, 9_000)]); m.extend(vec![(8, 0, 1_000); 64 * big as usize]); w.mint(&m);
    let mut b = w.block(); b.coinbase = vec![(w.script(1, 0), 7_000)]; w.apply(b).unwrap(); w.settle();
    macro_rules! mine { ($name:expr) => { w.mine_all().unwrap(); assert!(w.balanced() && w.pool.versions.is_empty(), "{}", $name); report($name, w); w.settle(); } }
    let fresh = |w: &mut World<K>| while (w.c.next() + 1) % w.c.rules.step != 1 { w.idle(1); };
    w.pay(0, 1, 60_000).unwrap(); mine!("new notes");
    let id = w.c.blocks.iter().find(|b| !b.coinbase.is_empty()).unwrap().coinbase_id(); let z = w.rng.dg();
    let p = w.users[1].w.build(&w.c, &[0], Some(vec![]), &[w.payee(2, 3_000)], X { ins: vec![(id, 0)], ..Default::default() }, vec![(w.script(1, 0), 7_000, 0)], 1, &z).unwrap(); w.finish(1, &p, &[1]).unwrap(); mine!("shielding");
    let p = w.users[2].w.build(&w.c, &[0], None, &[], X { outs: vec![(w.script(3, 0), 5_000)], ..Default::default() }, vec![], 1, &z).unwrap(); w.finish(2, &p, &[2]).unwrap(); mine!("unshielding");
    let p = w.build(0, &[two], &[w.payee(3, 5_000)]).unwrap(); w.finish(0, &p, &[0, 2]).unwrap(); mine!("two of three");
    let p = w.build(0, &[seven], &[w.payee(3, 5_000)]).unwrap(); w.finish(0, &p, &[1, 3, 5, 7, 9, 11, 13]).unwrap(); mine!("seven of fifteen");
    let p = w.build(0, &[0, 1], &[w.payee(4, 65_000)]).unwrap(); w.finish(0, &p, &[0]).unwrap(); mine!("two accounts at once");
    let p = w.build(3, &[0], &[w.payee(4, 1_000), w.payee(5, 1_000)]).unwrap(); assert_eq!(p.cells(), 2); w.finish(3, &p, &[3]).unwrap(); mine!("two cells");
    let p = w.build(3, &[0], &[w.payee(4, 1_000), w.payee(5, 1_000), w.payee(6, 1_000)]).unwrap(); assert_eq!(p.cells(), 3); w.finish(3, &p, &[3]).unwrap(); mine!("three cells");
    // either order, a stranger's join with a lift, and a higher fee
    for order in 0..3 { fresh(w); let p = w.build(4, &[0], &[w.payee(5, 2_000)]).unwrap(); let (o, (h, x)) = (p.opened(), draw(&w.c, &p).unwrap()); let (tx, ready) = (p.version(&w.cf.p, x, 0, &[]), w.ready(4, &o.items).unwrap());
        let facts = w.pv.facts(&o, ready.as_ref(), &w.view(4, h).draw(&tx), Some(w.pv.ranks.hand_off)).unwrap(); let mut a = Approved::default(); w.approve(&p, 0, 4, &[4], &mut a).unwrap();
        let b = w.pv.bundle(&o, &a.masks, None, &w.view(4, h).draw(&tx)).unwrap(); w.idle(w.c.rules.grid as u64); let g = w.c.rules.default_anchor(w.c.tip()); assert!(g > h && w.c.rules.default_x(g) == x);
        let held = if order == 0 { w.pv.sign_after(&facts, &o, &a.masks[0].signers, &w.view(4, g).draw(&tx)) } else { w.pv.join_halves(&facts, &b, &o.view(&[]), &w.view(7, g).draw(&tx)) }.unwrap(); w.send(release(tx, g, &held)).unwrap();
        if order == 2 { let up = p.version(&w.cf.p, x, 400, &[]); let held = w.pv.bump(&held, &o, &w.view(4, g).draw(&up)).unwrap(); w.send(release(up, g, &held)).unwrap(); assert_eq!(w.pool.versions.len(), 1); }
        mine!(["proof before signature", "a stranger joins", "a higher fee"][order]); }
    // a renewal across the boundary of an epoch, with no new signature
    let (e, step) = (w.cf.p.e(), w.c.rules.step); let next_x = |w: &World<K>| w.c.rules.default_x(w.c.rules.default_anchor(w.c.tip())); while (next_x(w) + 1) % e != 0 { w.idle(1); }
    let p = w.build(5, &[0], &[w.payee(6, 2_000)]).unwrap(); let mut a = Approved::default(); w.approve(&p, 0, 5, &[5], &mut a).unwrap(); let v = w.prove(5, &p, &a, 0).unwrap().0; let x = v.tx.mt.x as u64; w.send(v).unwrap();
    while x - w.c.tip() as u64 >= w.c.rules.remain[1] { w.idle(1); } assert_eq!(next_x(w), x + step);
    let v = w.prove(5, &p, &a, 0).unwrap().0; assert!(w.cf.p.epoch(v.tx.mt.x as u64) > w.cf.p.epoch(x)); w.send(v).unwrap(); mine!("renewal in the next epoch");
    let p = w.joint(&[(6, vec![], 0), (7, vec![w.payee(1, 3_000)], 0)], vec![], 0).unwrap(); let v = w.co_pay(&[6, 7], &p).unwrap().0; w.send(v).unwrap(); mine!("two payers");
    let p = w.joint(&[(1, vec![], 4_000), (2, vec![], 3_000), (3, vec![], 3_000)], vec![w.payee(8, 10_000)], 1).unwrap(); let v = w.co_pay(&[1, 2, 3], &p).unwrap().0; w.send(v).unwrap(); mine!("three payers, one payment in common");
    if big { let p = w.joint(&(0..8).map(|i| (i, vec![], 500)).collect::<Vec<_>>(), vec![w.payee(8, 4_000)], 1).unwrap(); let v = w.co_pay(&u[..8], &p).unwrap().0; w.send(v).unwrap(); mine!("eight payers");
        let (i, z) = (w.users[8].w.unspent().take(64).cloned().collect(), w.rng.dg()); let p = w.users[8].w.build(&w.c, &[0], Some(i), &vec![w.payee(0, 500); 60], X::default(), vec![], 60, &z).unwrap(); w.finish(8, &p, &[8]).unwrap(); mine!("sixty cells"); }
    // 17 epochs on, the notes are old: one host has kept its cache, and one is restored from its seed
    for _ in 0..17 * e { w.idle(1); if w.c.next() % e == 0 { w.session(7).unwrap(); } }
    w.pay(7, 0, 60_000).unwrap(); mine!("two old notes from a cache");
    w.users[6].w = World::restore(&w.users[6].dev, 1, &[]); w.users[6].history = History::new(&w.cf.p, 1); w.follow(); assert!(w.balanced()); w.pay(6, 5, 60_000).unwrap(); mine!("old notes after a restore");
    w.users[5].history.served = Some(circuits::sync::service::answer); w.pay(5, 0, 100_000).unwrap(); mine!("an old and a new note, with paths from a service");
    // aggregates that overlap, under two anchors; a conflict kills one version, which the relay cuts
    fresh(w); let ids: Vec<Dg> = (1..8).map(|i| w.pay(i, 0, 700).unwrap()).collect(); let a = w.pool.aggregate(&w.tower(), &w.c, &ids[..4]).unwrap();
    let p = w.build(1, &[0], &[w.payee(9, 800)]).unwrap(); let mut ap = Approved::default(); w.approve(&p, 0, 1, &[1], &mut ap).unwrap(); let v = w.prove(1, &p, &ap, 0).unwrap().0; assert_eq!(w.send(v.clone()), Err("relay.yield"));
    let b = w.force(&[v.clone()], v.h).unwrap(); w.apply(b).unwrap(); assert!(w.balanced() && w.pool.versions.len() == 6); report("a conflict", w);
    w.idle(w.c.rules.grid as u64 - 1); let b = w.pool.aggregate(&w.tower(), &w.c, &ids[2..6]).unwrap(); w.c.rules.min_new = 2;
    for x in [&a, &b] { w.pool.pull(w.reg, &w.c, &Pool::message(x, |id| *id != ids[0])).unwrap(); } let kept = w.pool.clone();
    w.mine(&[ids[1..6].to_vec(), vec![ids[6]]]).unwrap(); assert!(w.balanced()); report("cut, merged, lifted, sorted, two stamps", w);
    // a reorganization drops that block; the versions return and are merged again
    w.undo(1); w.idle(1); for p in kept.versions.values() { w.pool.admit(w.reg, &w.c, p.v.clone(), true).unwrap(); } w.pool.aggregates = kept.aggregates; mine!("merged again after a reorganization");
}
/// Accounts with ML-DSA-87 keys, on a registry with those circuits.
pub fn mldsa<K: Dk>(w: &mut World<K>, mut report: impl FnMut(&str, &World<K>)) { let u: Vec<usize> = (0..3).map(|_| w.user(1)).collect(); let z = w.users[0].dev.single(2, 0); let h = w.users[0].dev.hedge(&z);
    w.users[0].w.accts.push(crate::wallet::Acct::new(z, Some(h))); let two = w.share(2, 2, &u); w.mint(&[(0, 1, 9_000), (0, two, 9_000), (1, 0, 9_000)]); w.settle();
    for (name, acct, by) in [("ML-DSA-87, one of one", 1, &[0][..]), ("ML-DSA-87, two of three", two, &[1, 2])] { let p = w.build(0, &[acct], &[w.payee(2, 5_000)]).unwrap(); w.finish(0, &p, by).unwrap(); w.pay(1, 2, 1_000).unwrap();
        w.mine_all().unwrap(); assert!(w.balanced() && w.pool.versions.is_empty()); report(name, w); w.settle(); } }
