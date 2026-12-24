//! The validator's and the device's refusals, one for each rule, and a vector of the specification.
use ledger::bundle::{Act, Body, Mint, Plan, Request};
use ledger::chain::{Block, Chain, Pack};
use ledger::keys::{Account, Device, Label};
use ledger::net::{Net, MAX, MAX_BYTES};
use ledger::scenario::{Run, ToyLane, Wallet};
use ledger::{bytes, cmp, num, stamp, wire, Rng, W, Z};

#[test]
fn token_key() {
    let tk = Device::new([0; 32]).seat(&Net::test(), Label::Single(7)).1;
    assert_eq!(bytes(&[tk])[..4], [0xbc, 0x54, 0x7f, 0xbb]);
}

fn pack(bodies: Vec<Body>, anchor: u64) -> Pack {
    Pack { bodies, anchor, evidence: vec![] }
}
fn sorted(net: &Net, mut l: Vec<Body>) -> Vec<Body> {
    l.sort_by(|x, y| cmp(&x.head.txid(net), &y.head.txid(net)));
    l
}
/// A body with n random pairs, which passes the rules that read no proof.
fn made_up(net: &Net, rng: &mut Rng, n: usize) -> Body {
    let mut b = Body { pairs: (0..n).map(|_| (rng.word(), rng.word())).collect(), cm_chg: rng.word(), ..Default::default() };
    (b.head.n, b.head.branch, b.head.cells) = (n as u64, net.branch, (0..n.div_ceil(4)).map(|_| rng.word()).collect());
    b
}

#[test]
fn spends() {
    let (net, mut rng, mut lane) = (Net::test(), Rng::seeded(1), ToyLane(Rng::seeded(2)));
    let mut r = Run { chain: Chain::genesis(&net), blocks: vec![], objects: vec![], lane: &mut lane };
    let mut w = Wallet::single(&net, 1);
    r.fund(&net, &mut rng, &mut w, 4);
    let (to, notes) = (w.addr.pk, w.notes.clone());
    let (p, q) = (w.plan(&net, &mut rng, 2, &[to], 5, 0), w.plan(&net, &mut rng, 2, &[to], 5, 50));
    w.notes = notes;
    let again = w.plan(&net, &mut rng, 1, &[to], 5, 0);

    let check = |r: &Run, bodies, anchor| r.chain.check(&net, &Block { packs: vec![pack(bodies, anchor)], mints: vec![] }).err();
    let two = sorted(&net, vec![p.body(&net, 0, 3), q.body(&net, 0, 3)]);
    assert_eq!(check(&r, two.clone(), 4), None);
    assert_eq!(check(&r, two.iter().rev().cloned().collect(), 4), Some("sorted"));
    assert_eq!(check(&r, two.clone(), 5), Some("anchor"));
    assert_eq!(check(&r, vec![p.body(&net, 1, 3)], 4), Some("idx"));
    assert_eq!(check(&r, sorted(&net, vec![p.body(&net, 0, 3), again.body(&net, 0, 3)]), 4), Some("p0"));
    r.mine(&net, vec![pack(vec![p.body(&net, 0, 3)], 4)], None);
    assert_eq!(check(&r, vec![again.body(&net, 0, 3)], 4), Some("p0"));
    r.idle(&net, 45);
    assert_eq!(check(&r, vec![q.body(&net, 0, 3)], 4), None);
    r.idle(&net, 1);
    assert_eq!(check(&r, vec![q.body(&net, 0, 3)], 4), Some("expiry"));
    // In the next epoch the first word of an old version is still stored, and a new version needs a history that does not exist.
    r.idle(&net, 4096 + 520 - r.chain.len());
    assert_eq!(check(&r, vec![again.body(&net, 0, 3)], 4), Some("p0"));
    let Act::Spend { note, addr, .. } = &again.groups[0].pos[0].act else { panic!() };
    assert!(r.chain.epochs[0].read(&net.fin(&note.ka(&net, addr), 0)).is_none());
    // Two versions of one spend, dated 1 and 0, share the word dated 1: in one block, in either order, and in two blocks.
    let (l, mut new, mut old) = (r.chain.len(), made_up(&net, &mut rng, 1), made_up(&net, &mut rng, 1));
    (new.x, old.pairs[0].1) = (1, new.pairs[0].0);
    for name in ["p0", "p1"] {
        while (cmp(&old.head.txid(&net), &new.head.txid(&net)).is_lt()) != (name == "p0") {
            old.head.cells[0] = rng.word();
        }
        assert_eq!(check(&r, sorted(&net, vec![new.clone(), old.clone()]), l), Some(name));
    }
    r.mine(&net, vec![pack(vec![new], l)], None);
    assert_eq!(check(&r, vec![old.clone()], l), Some("p1"));
    // The last block of epoch 1 takes bundles of epoch 0, and the next does not.
    old.pairs[0].1 = rng.word();
    r.idle(&net, 8191 - r.chain.len());
    assert_eq!(check(&r, vec![old.clone()], 4), None);
    r.idle(&net, 1);
    assert_eq!(check(&r, vec![old.clone()], 4), Some("anchor"));
    assert_eq!(check(&r, vec![old], l), Some("age"));
}

#[test]
fn forms() {
    let (net, mut rng) = (Net::test(), Rng::seeded(3));
    let (mut chain, mint) = (Chain::genesis(&net), |id: u64, v| Mint { id: num(id), kappa: Z, v });
    chain.push(&net, &Block { packs: vec![], mints: vec![mint(1, 100)] });
    let one = made_up(&net, &mut rng, 5);
    let changes: [(Option<&str>, fn(&mut Body)); 19] = [
        (None, |_| ()),
        (None, |b| (b.head.vbal, b.fee) = (60, 40)),
        (Some("lnPool"), |b| (b.head.vbal, b.fee) = (60, 41)),
        (Some("lnFund"), |b| b.head.vbal = -1),
        (None, |b| (b.head.vbal, b.head.coin) = (-(MAX as i64), num(2))),
        (Some("vbal"), |b| (b.head.vbal, b.head.coin) = (-(MAX as i64) - 1, num(2))),
        (Some("lnOnce"), |b| b.head.coin = num(1)),
        (Some("count"), |b| (b.head.n, b.pairs, b.head.cells) = (0, vec![], vec![])),
        (Some("count"), |b| b.head.n += 1),
        (Some("count"), |b| _ = b.pairs.pop()),
        (Some("count"), |b| _ = b.head.cells.pop()),
        (Some("count"), |b| b.head.cells.push(Z)),
        (Some("nodup"), |b| b.pairs[0].1 = b.pairs[0].0),
        (Some("nodup"), |b| b.pairs[4].0 = b.pairs[0].1),
        (Some("nodup"), |b| b.cm_chg = b.pairs[2].1),
        (Some("branch"), |b| b.head.branch += 1),
        (Some("expiry"), |b| b.head.till = 1 << 32),
        (None, |b| b.head.memo = vec![Z; (MAX_BYTES - 463) / 32]),
        (Some("size"), |b| b.head.memo = vec![Z; (MAX_BYTES - 463) / 32 + 1]),
    ];
    for (i, (name, f)) in changes.iter().enumerate() {
        let mut b = Block { packs: vec![pack(vec![one.clone()], 1)], mints: vec![] };
        f(&mut b.packs[0].bodies[0]);
        assert_eq!((i, chain.check(&net, &b).err()), (i, *name));
        assert_eq!(wire::block_len(&b), wire::block(&b).len());
    }
    let check = |packs, mints| chain.check(&net, &Block { packs, mints }).err();
    let mut many = |k: usize, n| sorted(&net, (0..k).map(|_| made_up(&net, &mut rng, n)).collect());
    assert_eq!(check(vec![pack(vec![], 1)], vec![]), Some("anchor"));
    assert_eq!(check(vec![pack(many(1, 4096), 1)], vec![]), Some("count"));
    let mut coins = many(2, 1);
    coins.iter_mut().for_each(|b| b.head.coin = num(2));
    assert_eq!(check(vec![pack(sorted(&net, coins), 1)], vec![]), Some("lnOnce"));
    let mut spent = one.clone();
    spent.head.coin = num(2);
    assert_eq!(check(vec![pack(vec![spent], 1)], vec![mint(2, 1)]), Some("lnOnce"));
    for (name, mints) in [
        (None, vec![mint(2, MAX)]),
        (Some("mint"), vec![mint(2, MAX + 1)]),
        (Some("lnOnce"), vec![mint(0, 1)]),
        (Some("lnOnce"), vec![mint(1, 1)]),
        (Some("lnOnce"), vec![mint(2, 1), mint(2, 1)]),
    ] {
        assert_eq!(check(vec![], mints), name);
    }
    let stamps = |l: Vec<Body>| l.into_iter().map(|b| pack(vec![b], 1)).collect::<Vec<_>>();
    assert_eq!(check(stamps(many(32, 1)), vec![]), None);
    assert_eq!(check(stamps(many(2, 1)).into_iter().rev().collect(), vec![]), Some("sorted"));
    assert_eq!(check(stamps(many(33, 1)), vec![]), Some("85"));
    assert_eq!(check(vec![pack(many(4095, 1), 1)], vec![]), None);
    assert_eq!(check(vec![pack(many(4096, 1), 1)], vec![]), Some("85"));
    assert_eq!(check(vec![Pack { evidence: vec![0; MAX_BYTES + 1], ..pack(many(1, 1), 1) }], vec![]), Some("size"));
    // The limit on bytes comes before those on leaves and blocks at the test parameters, so these are lowered.
    let mut low = Net::test();
    (low.room, low.d_h) = (6, 2);
    let mut short = Chain::genesis(&low);
    let block = |mints: u64| Block { packs: vec![pack(vec![one.clone()], 0)], mints: (1..=mints).map(|i| mint(i, 1)).collect() };
    assert_eq!((short.check(&low, &block(0)).err(), short.check(&low, &block(1)).err()), (None, Some("room")));
    short.push_empty(&low, 3);
    assert_eq!(short.check(&low, &block(0)).err(), Some("room"));
}

#[test]
fn encodings() {
    let (net, mut rng) = (Net::test(), Rng::seeded(4));
    let mut body = made_up(&net, &mut rng, 3);
    (body.head.till, body.head.coin, body.head.lane, body.head.vbal) = (7, num(1), num(2), -5);
    let b = Block { packs: vec![pack(vec![body], 9)], mints: vec![Mint { id: num(3), kappa: Z, v: 4 }] };
    let x = wire::block(&b);
    assert_eq!(wire::parse_block(&x), Some(b));
    let anchor = x.len() - 76 - 9;
    // an unknown flag; an expiry, an id and a digest that are present and 0; an anchor for each body
    for (at, v) in [(8, 15), (21, 0), (25, 0), (57, 0), (anchor, 0), (anchor, 2)] {
        let mut y = x.clone();
        y[at] = v;
        assert_eq!((at, wire::parse_block(&y)), (at, None));
    }
    assert!(wire::parse_block(&x[..x.len() - 1]).is_none() && wire::parse_block(&[&x[..], &[0]].concat()).is_none());
    assert!(wire::parse_block(&wire::block(&Block { packs: vec![pack(vec![], 9)], mints: vec![] })).is_none());
}

#[test]
fn statements() {
    let (net, a) = (Net::test(), num(9));
    let root =
        |l: &[&[u64]], a: &W| stamp::root(&net, &l.iter().map(|b| b.iter().map(|x| num(*x)).collect()).collect::<Vec<_>>(), a);
    assert!(root(&[&[1, 2], &[3, 4, 5, 6]], &a).is_some());
    let bad: [&[&[u64]]; 6] = [&[], &[&[]], &[&[1, 2, 3]], &[&[1, 0]], &[&[1, 1]], &[&[1, 2], &[2, 3]]];
    assert!(bad.iter().all(|l| root(l, &a).is_none()) && root(&[&[1, 2]], &Z).is_none());
    let many = |n: u64| stamp::root(&net, &(0..n).map(|i| vec![num(2 * i + 1), num(2 * i + 2)]).collect::<Vec<_>>(), &a);
    assert!(many(4095).is_some() && many(4096).is_none());
}

#[test]
fn device() {
    let (net, mut rng, mut lane) = (Net::test(), Rng::seeded(5), ToyLane(Rng::seeded(2)));
    let mut r = Run { chain: Chain::genesis(&net), blocks: vec![], objects: vec![], lane: &mut lane };
    let (mut w, mut s) = (Wallet::single(&net, 1), Wallet::shared(&net, 3, 2, 3));
    r.fund(&net, &mut rng, &mut w, 3);
    r.fund(&net, &mut rng, &mut s, 1);
    let to = [w.addr.pk];
    let (p, shared) = (w.plan(&net, &mut rng, 2, &to, 5, 50), s.plan(&net, &mut rng, 1, &to, 5, 50));
    let changes: [(Option<&str>, fn(&mut Plan)); 20] = [
        (None, |_| ()),
        (Some("branch"), |p| p.head.branch += 1),
        (Some("dSome"), |p| (p.groups, p.head.cells) = (vec![], vec![])),
        (Some("dSome"), |p| drop(p.groups[0].pos.pop())),
        (Some("dLen"), |p| p.head.memo = vec![Z; 65536]),
        (Some("dLen"), |p| p.head.cells = vec![Z; 65536]),
        (Some("80"), |p| p.head.cells.push(Z)),
        (Some("dCell"), |p| p.head.cells[0][0] ^= 1),
        (Some("dCell"), |p| p.groups[0].pos[3].beta[0] ^= 1),
        (Some("dCell"), |p| p.groups[0].pos[1].theta[0] ^= 1),
        (Some("dCell"), |p| p.groups[0].zeta[0] ^= 1),
        (Some("dCell"), |p| p.groups[0].link.e_max = 5),
        (Some("dCell"), |p| p.fee.cap += 1),
        (Some("dCell"), |p| p.fee.pk[0] ^= 1),
        (Some("dCell"), |p| {
            if let Act::Output { note, .. } = &mut p.groups[0].pos[2].act {
                note.v += 1
            }
        }),
        (Some("dCell"), |p| {
            if let Act::Output { note, .. } = &mut p.groups[0].pos[2].act {
                note.pk[0] ^= 1
            }
        }),
        (Some("77"), |p| p.head.till = 0),
        (Some("dNet"), |p| p.head.vbal = 1),
        (Some("75"), |p| p.head.n += 1),
        (Some("86"), |p| p.head.n -= 1),
    ];
    for (i, (name, f)) in changes.iter().enumerate() {
        let mut q = p.clone();
        f(&mut q);
        assert_eq!((i, w.devices[0].approve(&net, w.label, &w.account, &q).err()), (i, *name));
    }
    // An action that the request does not show, in a full group.
    let rq = Request { spends: vec![(w.notes[0], w.addr)], cap: 10, till: 50, ..Default::default() };
    let mut hidden = Plan::new(&net, &w.account, &rq, rng.word()).unwrap();
    hidden.head.n = 4;
    assert_eq!(w.devices[0].approve(&net, w.label, &w.account, &hidden).err(), Some("75"));

    // Accounts that the host makes up.
    let ask = |w: &Wallet, label, a: &Account, p: &Plan| w.devices[0].approve(&net, label, a, p).err();
    let with = |a: &Account, t, seats: &[(W, W)]| Account::new(&net, t, seats.to_vec(), a.vr);
    let (own, seats, host) = (w.account.policy.seats[0], &s.account.policy.seats, (num(1), num(2)));
    assert_eq!(Device::new([9; 32]).approve(&net, w.label, &w.account, &p).err(), Some("72"));
    assert_eq!(ask(&w, w.label, &Account { avk: s.account.avk, ..w.account.clone() }, &shared), Some("57"));
    assert_eq!(ask(&w, w.label, &Account { vr: Z, ..w.account.clone() }, &p), Some("57"));
    assert_eq!(ask(&w, w.label, &Account::new(&net, 1, vec![own], Z), &p), Some("72"));
    for (t, seats) in [(0, vec![own]), (1, vec![own, host]), (1, vec![(own.0, Z)])] {
        assert_eq!(ask(&w, w.label, &with(&w.account, t, &seats), &p), Some("72"));
    }
    assert_eq!(ask(&s, s.label, &s.account, &shared), None);
    assert_eq!(ask(&w, s.label, &s.account, &shared), Some("72"));
    assert_eq!(ask(&s, Label::Shared(num(2)), &s.account, &shared), Some("84"));
    assert_eq!(ask(&s, s.label, &with(&s.account, 1, seats), &shared), Some("84"));
    assert_eq!(ask(&s, s.label, &with(&s.account, 4, seats), &shared), Some("65"));
    assert_eq!(ask(&s, s.label, &with(&s.account, 2, &[&seats[..], &[host; 14]].concat()), &shared), Some("65"));
    let mut high = s.account.clone();
    high.policy.t = 17;
    assert_eq!(shared.device_checks(&net, &high).err(), Some("78"));
}
