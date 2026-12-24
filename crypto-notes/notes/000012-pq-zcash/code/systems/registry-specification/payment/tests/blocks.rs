//! Block rules. Each altered block is refused by the named check, and accepted once that check is deleted.
use auth::{Signer, Single};
use base::*;
use payment::{leaf::*, ledger::*, schedule::*, tx::*, witness::*};

/// Ideal proofs behind one byte that gives the stamp's level; a cover ends in its number of cuts.
struct Levels;
impl Verifier for Levels {
    fn stamp(&self, b: &[u8], a: &[Dg]) -> bool { Ideal.stamp(&b[1..], a) }
    fn shape(&self, i: usize, o: usize) -> bool { Ideal.shape(i, o) }
    fn level(&self, b: &[u8]) -> u32 { b[0] as u32 }
    fn map(&self, _: &[u8], a: &[Dg]) -> Option<(Dg, usize)> { Some((b2("pq-map", &bytes(&a.concat())), 1)) }
    fn cover(&self, b: &[u8], r: &[Dg]) -> bool { Ideal.cover(&b[..32], r) }
    fn cuts(&self, b: &[u8]) -> usize { b[32] as usize }
    fn cert(&self, p: &Params, n: &Node, r: &Dg, s: &[(Dg, u64)], c: &Dg, b: &[u8]) -> bool { Ideal.cert(p, n, r, s, c, &b[..32]) }
}
const ME: Dg = [3; 4];
struct World { p: Params, ch: Chain, s: Single, r: Rng, coins: Vec<Coin> }
impl World {
    fn new(edit: impl Fn(&mut Params)) -> World {
        let (mut p, mut r) = (Params::short(4, [3, 2, 4, 6, 5]), Rng::new(1));
        (p.range, p.cover_life) = (4, 6);
        edit(&mut p);
        let s = Single::new(r.dg(), 0, auth::TEST);
        let mut coins: Vec<Coin> = (0..8).map(|_| coin(&mut r, s.pol(), 900_000)).collect();
        let ch = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
        for c in &mut coins { c.pos = ch.find(&c.note.cm())[0]; }
        let mut w = World { p, ch, s, r, coins };
        let mut b = w.empty();
        b.txs[0] = Tx { xout: vec![(ME, 5000, 0), (ME, 5000, 0)], ..w.coinbase() }.encode(&w.p);
        w.ch.apply(&Levels, &b).unwrap();
        w.wait(2);
        w
    }
    fn coinbase(&self) -> Tx { Tx { expiry: self.ch.tip() as u32 + 1, ..Default::default() } }
    fn empty(&self) -> Block { Block { txs: vec![self.coinbase().encode(&self.p)], ..Default::default() } }
    fn wait(&mut self, to: u64) { while self.ch.tip() < to { let b = self.empty(); self.ch.apply(&Levels, &b).unwrap(); } }
    /// One transaction for each plan, edited by f, and one stamp of the given level for each.
    fn paying(&mut self, levels: &[u8], f: &dyn Fn(&mut Plan)) -> Block {
        let (p, mut b) = (self.p.clone(), self.empty());
        for (i, l) in levels.iter().enumerate() {
            let c = self.coins.pop().unwrap();
            let ins = vec![slots(&self.ch, &c, true, 1, &mut Log::default()).unwrap().remove(0), InW::default()];
            let outs = [900_000, 0].map(|v| (OutW { note: coin(&mut self.r, c.pol, v).note, ..Default::default() }, [1; 16])).to_vec();
            let mut pl = Plan { ins, outs, base: 2, k: 3, level: 1, theta: self.r.dg(), pol: c.pol, ctx: self.ch.anchor(), ..Default::default() };
            f(&mut pl);
            let tx = Tx { expiry: p.expiry(self.ch.tip() / p.e + 1), parts: vec![pl.part(&p)], ..Default::default() };
            let w = pl.wit(&p, &tx, 0, self.s.sign(&pl.msg(&p, &tx)));
            b.txs.push(tx.encode(&p));
            b.evidence.push((vec![i as u32], [vec![*l], Ideal::prove(&p, &w).unwrap()].concat()));
        }
        b
    }
    /// A transparent payment from the listed outputs of block 1.
    fn transparent(&self, from: &[usize], f: &dyn Fn(&mut Tx), g: &dyn Fn(&mut Tx)) -> Vec<u8> {
        let mut o: Vec<Dg> = self.ch.xutxo.keys().copied().collect();
        o.sort();
        let mut x = Tx { xin: from.iter().map(|i| (o[*i], 5000, 0)).collect(), xprev: vec![ME; from.len()], xout: vec![(Z, 5000 * from.len() as u64 - 1000, 0)], ..self.coinbase() };
        f(&mut x);
        x.xauth = (0..from.len()).map(|i| xsign(&ME, &x.sighash(&self.p), i)).collect();
        g(&mut x);
        x.encode(&self.p)
    }
    fn only(&self, name: &'static str, b: &Block) {
        assert_eq!(self.ch.clone().apply(&Levels, b), Err(name));
        assert_eq!(without(&[name], || self.ch.clone().apply(&Levels, b)), Ok(()), "{name}");
    }
    fn with(&self, txs: Vec<Vec<u8>>) -> Block { let mut b = self.empty(); b.txs.extend(txs); b }
    fn minting(&self, x: Tx) -> Block { Block { txs: vec![x.encode(&self.p)], ..Default::default() } }
}
fn coin(r: &mut Rng, pol: Dg, v: u64) -> Coin { let nk = r.dg(); Coin { note: Note { a: 0, v, rcm: r.dg(), pk: pk(&nk, &pol), sp: Z }, nk, pol, ..Default::default() } }
fn cover(g: u64, ix: &[u32], roots: &[Dg], cuts: u8) -> Option<(u64, Vec<u32>, Vec<u8>)> { Some((g, ix.to_vec(), [Ideal::cover(&ix.iter().map(|i| roots[*i as usize]).collect::<Vec<_>>()), vec![cuts]].concat())) }

#[test] fn stamps() {
    let mut w = World::new(|_| ());
    let go = |w: &World, b: &Block| w.ch.clone().apply(&Levels, b);
    for l in 0..16 { let b = World::new(|_| ()).paying(&[l], &|_| ()); assert_eq!(go(&w, &b), if l <= 6 || l == 10 { Ok(()) } else { Err("stamp.level") }); }
    for levels in [[10, 10], [6, 0]] { let b = World::new(|_| ()).paying(&levels, &|_| ()); w.only("stamp.load", &b); }
    let good = w.paying(&[10, 5], &|_| ());
    assert_eq!(go(&w, &good), Ok(()));
    let mut b = good.clone(); b.evidence.push(b.evidence[1].clone()); w.only("stamp.empty", &b);
    let mut b = good.clone(); b.evidence.pop(); w.only("block.covered", &b);
    let mut b = good.clone(); b.evidence[1].1[5] ^= 1; w.only("block.stamp", &b);
    let mut b = good.clone(); b.evidence[1].0[0] = 2; assert_eq!(go(&w, &b), Err("stamp.index"));
    let mut b = good.clone(); b.evidence[0] = (vec![0, 0, 0], [&b.evidence[0].1[..], &b.evidence[0].1[1..], &b.evidence[0].1[1..]].concat()); w.only("stamp.width", &b);
    for (name, caps) in [("block.slots", [3, 1 << 20, 9]), ("block.bodies", [9, 500, 9]), ("block.stamps", [9, 1 << 20, 1])] { let mut w = World::new(|p| p.caps = caps); let b = w.paying(&[0, 0], &|_| ()); w.only(name, &b); }
}

#[test] fn covers() {
    let mut w = World::new(|_| ());
    w.wait(3);
    for _ in 0..2 { let b = w.paying(&[10, 0], &|_| ()); w.ch.apply(&Levels, &b).unwrap(); }
    let roots = w.ch.roots[&1].clone();
    let with = |w: &World, c| Block { cover: c, ..w.empty() };
    w.only("cover.ended", &with(&w, cover(1, &[0, 1, 2, 3], &roots, 0)));
    w.wait(7);
    w.only("cover.all", &with(&w, cover(1, &[0, 1, 2, 2], &roots, 0)));
    w.only("cover.cuts", &with(&w, cover(1, &[0, 1, 2, 3], &roots, 65)));
    w.only("cover.proof", &with(&w, cover(1, &[0, 1, 2, 3], &[roots[1]; 4], 0)));
    w.only("cover.bytes", &with(&w, cover(1, &[0, 1, 2, 3].repeat(6000), &roots, 0)));
    assert_eq!(w.ch.clone().apply(&Levels, &with(&w, cover(0, &[], &roots, 0))), Err("cover.range"));
    assert_eq!(w.ch.clone().apply(&Levels, &with(&w, cover(1, &[0, 1, 2, 3, 4], &[Z; 5], 0))), Err("cover.index"));
    let mut late = World { ch: w.ch.clone(), ..World::new(|_| ()) };
    late.wait(12);
    assert_eq!(late.ch.clone().apply(&Levels, &with(&late, cover(1, &[0, 1, 2, 3], &roots, 0))), Ok(()));
    late.wait(13);
    w.ch.apply(&Levels, &with(&w, cover(1, &[3, 0, 1, 2, 0], &roots, 64))).unwrap();
    w.only("cover.once", &with(&w, cover(1, &[0, 1, 2, 3], &roots, 0)));
    late.only("cover.late", &with(&late, cover(1, &[0, 1, 2, 3], &roots, 0)));
}

/// A validator that skips evidence takes a false proof until a deep cover is due.
#[test] fn skipped_evidence() {
    let mut w = World::new(|_| ());
    w.wait(3);
    let mut b = w.paying(&[10], &|_| ());
    b.evidence[0].1[5] ^= 1;
    w.ch.apply(&Levels, &Chain::prune(&Levels, &b).unwrap()).unwrap();
    w.wait(7);
    assert!(!w.ch.settled() && without(&["skip.covered"], || w.ch.settled()));
    let b = Block { cover: cover(1, &[0], &w.ch.roots[&1], 0), ..w.empty() };
    w.ch.apply(&Levels, &b).unwrap();
    w.wait(11);
    assert!(!w.ch.settled() && without(&["skip.deep"], || w.ch.settled()));
    w.wait(12);
    assert!(w.ch.settled());
}

#[test] fn certificates() {
    let mut w = World::new(|p| p.snat = 1);
    let cert = |w: &mut World, id: u64| Block { certs: vec![Ideal::cert(&mut w.ch, id)], ..w.empty() };
    while w.ch.due().is_empty() { let t = w.ch.tip(); w.wait(t + 1); }
    let good = cert(&mut w, 3);
    let mut b = good.clone(); b.certs[0].root[0] ^= 1; w.only("cert.proof", &b);
    let mut b = good.clone(); b.certs[0].proof.resize(81921, 0); w.only("cert.bytes", &b);
    let mut b = good.clone(); b.certs.push(b.certs[0].clone()); w.only("cert.first", &b);
    let mut b = good.clone(); b.certs[0].id = 4; assert_eq!(w.ch.clone().apply(&Levels, &b), Err("cert.node"));
    let early = World { ch: { let mut c = w.ch.clone(); c.p.fin = 1; c }, ..World::new(|_| ()) };
    early.only("cert.closed", &good);
    // validators that ran late built the node's tile themselves
    let mut late = World::new(|p| p.snat = 1);
    while !late.ch.lane_c.iter().any(|r| (r.a, r.b) == (3, 5)) { let t = late.ch.tip(); late.wait(t + 1); }
    let b = cert(&mut late, 5); late.only("cert.useful", &b);
    // an era's certificate and one for a node inside it
    let mut late = World::new(|p| (p.snat, p.x) = (1, 0));
    while late.ch.lane_c.last().map_or(0, |r| r.b) < 5 { let t = late.ch.tip(); late.wait(t + 1); }
    while late.ch.streams.len() < 6 { let t = late.ch.tip(); late.wait(t + 1); }
    let both = Block { certs: vec![Ideal::cert(&mut late.ch, 3), Ideal::cert(&mut late.ch, 6)], ..late.empty() };
    late.only("cert.nested", &both);
    let b = cert(&mut late, 6); late.ch.apply(&Levels, &b).unwrap(); let t = late.ch.tip(); late.wait(t + 2);
    let b = cert(&mut late, 3); late.only("cert.useful", &b);
}

#[test] fn transactions() {
    let w = World::new(|_| ());
    let keep = |_: &mut Tx| ();
    assert_eq!(w.ch.clone().apply(&Levels, &w.with(vec![w.transparent(&[0, 1], &keep, &keep)])), Ok(()));
    w.only("x.once", &w.with(vec![w.transparent(&[0, 0], &keep, &keep)]));
    w.only("x.once", &w.with(vec![w.transparent(&[0], &keep, &keep), w.transparent(&[0], &|x| x.xout[0].1 -= 1, &keep)]));
    w.only("x.auth", &w.with(vec![w.transparent(&[0], &keep, &|x| x.xout[0].0 = [9; 4])]));
    w.only("x.input", &w.with(vec![w.transparent(&[0], &|x| (x.xin[0].1, x.xout[0].1) = (9000, 8000), &keep)]));
    w.only("x.script", &w.with(vec![w.transparent(&[0], &|x| x.xprev[0] = Z, &keep)]));
    w.only("tx.amounts", &w.with(vec![w.transparent(&[0], &|x| x.xout = vec![(Z, 9000, 0), (Z, 5000u64.wrapping_neg(), 0)], &keep)]));
    w.only("tx.expiry", &w.with(vec![w.transparent(&[0], &|x| x.expiry -= 1, &keep)]));
    w.only("tx.outputs", &w.with(vec![w.transparent(&[0], &|x| x.xout.clear(), &keep)]));
    let c = w.coinbase();
    w.only("tx.coinbase.height", &w.minting(Tx { expiry: c.expiry + 1, ..c.clone() }));
    w.only("tx.coinbase.outs", &w.minting(Tx { xout: vec![(Z, 1, 0); 17], ..c.clone() }));
    w.only("tx.mint.count", &w.minting(Tx { mints: vec![(Z, [0; 16], 1); 17], ..c.clone() }));
    w.only("tx.mint.count", &w.minting(Tx { mints: vec![(Z, [0; 16], 0)], ..c.clone() }));
    w.only("block.claim", &w.minting(Tx { xout: vec![(Z, w.p.subsidy + 1, 0)], ..c.clone() }));
    w.only("tx.coinbase.empty", &Block { txs: vec![w.transparent(&[0], &keep, &keep)], ..Default::default() });
    let mut b = w.empty(); b.txs[0].push(0);
    assert!(w.ch.clone().apply(&Levels, &b) == Err("tx.decode") && without(&["tx.canonical"], || w.ch.clone().apply(&Levels, &b)).is_ok());
    let mut x = World::new(|_| ()); x.ch.p.exact = true; x.only("block.claim.exact", &x.empty());
    let mut x = World::new(|_| ()); x.ch.pool = 100; let b = x.paying(&[0], &|_| ()); x.only("block.pool", &b);
    let mut x = World::new(|_| ()); let b = x.paying(&[0], &|_| ()); x.ch.p.grid = 2; x.only("part.anchor.grid", &b);
}
