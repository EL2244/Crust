mod common; use common::*; use delivery::{Stock, L34};
fn sizes<K: Dk>() -> [usize; 4] { let r = Rules::short(Params::SMALL, K::CT); let cf = config(&r, System::StandIn, Shapes::TEST); let mut w = World::<K>::new(r, cf, Box::leak(Box::new(granting(&cf))), 1);
    let (a, b) = (w.user(1), w.user(1)); w.mint(&[(a, 0, 5000), (a, 0, 4000)]); w.settle(); let p = w.build(a, &[0], &[w.payee(b, 6000)]).unwrap(); let h = w.c.rules.default_anchor(w.c.tip());
    let tx = p.version(&w.c.rules.p, w.c.rules.default_x(h), 0, &[]); assert_eq!(Tx::parse(&tx.encode(), K::CT), Ok(tx.clone())); let n = tx.body().len();
    let v = w.grant(tx, h); w.pool.admit(w.reg, &w.c, v, false).unwrap(); w.mine_all().unwrap();
    assert!(w.balanced() && w.users[b].w.balance() == 6000 && w.users[b].w.notes[0].text.as_deref() == Some(&b"thanks"[..]) && w.users[a].w.sent.len() == 1 && w.users[a].w.balance() == 3000 - 400);
    [n, n - 592 - K::CT, K::CT, w.address(a, 0).encode().len()] }
#[test] fn bodies_and_addresses() { assert_eq!(sizes::<L34>(), [2453, 373, 1488, 1507]); assert_eq!(sizes::<Stock>(), [2581, 373, 1616, 1667]); }
#[test] fn defaults() { let r = specified(); let h = r.default_anchor(1000); assert_eq!((h, r.default_x(h)), (984, 1087)); assert_eq!((r.anchors(0), r.anchors(11), r.anchors(26), r.anchors(27)), ([-8, -8], [0, -8], [8, 0], [16, 8])); }
#[test] fn vectors() { assert_eq!([vector(1), vector(2)], VECTORS); }
/// Each layout that fits is drawn about equally often: (spends, payees, own outputs), cells, layouts.
#[test] fn layouts_are_uniform() { for (q, c, k) in [((1, 1, 0), 1, 2), ((3, 0, 0), 1, 6), ((3, 1, 1), 2, 96)] { let mut seen = std::collections::HashMap::new();
    for n in 0..200 * k { *seen.entry(format!("{:?}", layout(&[q], 0, c, &[n, 0, 0, 0]).unwrap())).or_insert(0) += 1; } assert!(seen.len() as u64 == k && seen.values().all(|x| (120..280).contains(x)), "{q:?} {}", seen.len()); } }
#[test] fn cells_and_layouts() { let mut n = 0; for s in 0..9 { for p in 0..5 { for o in 0..4 { for (s2, p2, o2) in [(0, 0, 0), (1, 0, 1), (0, 1, 0), (3, 2, 1)] { for com in 0..2 { let q = [(s, p, o), (s2, p2, o2)]; let c = cells(&q, com);
    let l = layout(&q, com, c, &[n, 1, 2, 3]).unwrap(); n += 1; assert!(c == 1 || layout(&q, com, c - 1, &Z).is_err()); assert!(l[4 * c - 4].mask() == Some(0) && (p2 == 0 || l.iter().enumerate().any(|(i, x)| i % 4 < 2 && x.mask() == Some(1))));
    assert!(l.iter().enumerate().all(|(i, x)| i % 4 < 2 || !matches!(x, Place::Spend(..))) || l.iter().filter(|x| matches!(x, Place::Dummy(_))).count() == (s == 0) as usize + (s2 == 0 && p2 > 0) as usize);
    for (i, x) in l.iter().enumerate() { assert!(match x { Place::Pay(..) | Place::Common(_) => i % 4 == 2, Place::Own(..) => i % 4 >= 2, Place::Dummy(_) => i % 4 < 2, Place::Fee => i == 4 * c - 1, _ => true }); } } } } } } }
