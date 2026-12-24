//! Forgeries against the wallet relation. Each is refused, and a block that carries it is accepted once the named checks are deleted.
//! Every witness is also proved and verified on a small, insecure shape, with the same verdict.
use auth::{Signer, Single};
use base::*;
use payment::{leaf::*, ledger::*, schedule::*, tile::*, tx::*, witness::*};
use prover::{circuit::Shape, field::{kinv, kmul}, prove::prove_dbg, verify::verify};

const V: u64 = 900_000;
/// own: the attacker's notes (the last in asset 7); spent: one that it spent in epoch 1; theirs: two notes of another account.
struct World { p: Params, ch: Chain, me: Single, other: Single, r: Rng, own: Vec<Coin>, spent: Coin, theirs: Vec<Coin> }

fn proved(p: &Params, w: &Wit) -> Option<Vec<u8>> {
    let cl = Class { ins: w.ins.len(), outs: w.outs.len(), bus: false };
    let ci = setup(p, &cl, &Shape::parse(stamp::LEAF_TEST_1471)).0;
    let real = (0..9).find_map(|i| { let x = witness(p, &cl, &ci, w).0; let s = x.x; prove_dbg(&ci, &ci.vk, x, &[i; 4], false, &mut Default::default()).map(|q| verify(&ci, &s, &q).0) }).unwrap();
    let token = Ideal::prove(p, w).ok();
    assert_eq!(real, token.is_some());
    token
}

impl World {
    /// Epochs have 4 blocks and eras 6 epochs. After 22 blocks the spent note is in a tile and out of the window.
    fn new(blocks: u64) -> World {
        let (p, mut r) = (Params::short(4, [3, 2, 4, 6, 5]), Rng::new(1));
        let (me, other) = (Single::new(r.dg(), 0, auth::TEST), Single::new(r.dg(), 0, auth::TEST));
        let mut c: Vec<Coin> = [(0, &me), (0, &me), (7, &me), (0, &me), (0, &other), (0, &other)].map(|(a, s)| coin(&mut r, s.pol(), a, V)).into();
        let ch = Chain::new(&p, &c.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>());
        for c in &mut c { c.pos = ch.find(&c.note.cm())[0]; }
        let mut w = World { p, ch, me, other, r, theirs: c.split_off(4), spent: c.pop().unwrap(), own: c };
        while w.ch.tip() < blocks {
            let b = if w.ch.tip() == 5 { let pl = w.plan(vec![w.honest(&w.spent.clone())], &[(0, V)]); w.block(&[pl], &|_| (), &|_, _| ()).unwrap() } else { w.empty(vec![]) };
            w.ch.apply(&Ideal, &b).unwrap();
        }
        assert!(blocks < 22 || slots(&w.ch, &w.spent, true, 1, &mut Log::default()).err() == Some(Fail::Spent));
        w
    }
    fn empty(&self, mints: Vec<(Dg, Hdr, u64)>) -> Block { Block { txs: vec![Tx { expiry: self.ch.tip() as u32 + 1, mints, ..Default::default() }.encode(&self.p)], ..Default::default() } }
    fn f(&self) -> u64 { self.ch.anchor().f }
    fn honest(&self, c: &Coin) -> InW { let mut v = slots(&self.ch, c, true, 1, &mut Log::default()).unwrap(); assert_eq!(v.len(), 1); v.remove(0) }
    /// A spend of a note in the forest, with no lookups.
    fn bare(&self, c: &Coin) -> InW { InW { real: 1, spend: 1, nk: c.nk, pol: c.pol, note: c.note, pos: c.pos, inc: self.ch.incl(self.ch.anchor().h, c.pos.height, c.pos.index), ..Default::default() } }
    /// A spend of a note that was never made.
    fn invented(&mut self) -> InW { let c = coin(&mut self.r, self.me.pol(), 0, V); let f = self.f(); InW { real: 1, spend: 1, nk: c.nk, pol: c.pol, note: c.note, pos: Pos { epoch: f, ..c.pos }, c: f, c2: f, ..Default::default() } }
    /// The second spend of the spent note, along the tiles that an unspent note of its age reads, and the place of the tile that holds its key.
    fn again(&self) -> (InW, usize) {
        let h = self.honest(&self.own[0]);
        let mut w = InW { cover: 1, recs: h.recs, dir: h.dir, eras: h.eras, look: h.look, ..self.bare(&self.spent) };
        let mut at = None;
        for i in 0..w.look.len() { if w.look[i].used == 1 { match self.absent(&w.recs[i], &w.recs[i].key(&self.spent.mk())) { Some(a) => w.look[i].w = a, None => at = Some(i) } } }
        (w, at.unwrap())
    }
    fn absent(&self, r: &Rec, k: &Key) -> Option<Absent> { self.ch.ar.tiles[r].serve(0, 0).open(&self.p, r, 0, 0, k).unwrap() }
    /// The tile leaf that has the spent note's key as the lower (0) or upper (1) end of a gap.
    fn beside(&self, r: &Rec, upper: usize) -> Absent { let t = &self.ch.ar.tiles[r]; let g = t.arr.iter().position(|k| *k == r.key(&self.spent.mk())).unwrap() - upper;
        Absent { keys: t.arr[g - g % 2..][..3].try_into().unwrap(), gap: (g % 2) as u8, path: t.tree.path(g / 2) } }
    /// The spent note, moved to epoch 1 by the tile of epoch 0.
    fn first_epoch(&self) -> (InW, usize) {
        let dir = &self.ch.ar.view[&self.ch.anchor().h][2];
        let (j, i) = (0..dir.len()).find_map(|j| Some((j, self.ch.covers[j].iter().position(|r| (r.a, r.b) == (0, 1))?))).unwrap();
        let mut w = InW { cover: 1, recs: self.ch.covers[j].clone(), dir: dir.path(j), look: vec![Look::default(); 4], c2: 1, ..self.bare(&self.spent) };
        w.look[i] = Look { used: 1, inner: 1, era: 0, w: self.absent(&w.recs[i], &w.recs[i].key(&self.spent.mk())).unwrap() };
        (w, i)
    }
    /// outs: (asset, value), all to the attacker
    fn plan(&mut self, mut ins: Vec<InW>, outs: &[(u64, u64)]) -> Plan {
        ins.resize(2, InW::default());
        let mut o: Vec<_> = outs.iter().map(|&(a, v)| (OutW { note: coin(&mut self.r, self.me.pol(), a, v).note, coord: (a > 0) as u64, is_ck: 0 }, [1; 16])).collect();
        while o.len() < 2 { o.push((OutW { note: coin(&mut self.r, Z, 0, 0).note, ..Default::default() }, [1; 16])); }
        Plan { ins, outs: o, base: 2, k: 3, level: 1, asset: outs.iter().map(|o| o.0).max().unwrap(), theta: self.r.dg(), pol: self.me.pol(), ctx: self.ch.anchor(), ..Default::default() }
    }
    /// ft edits the transaction before it is signed, and fw the witness of part i
    fn block(&self, pl: &[Plan], ft: &dyn Fn(&mut Tx), fw: &dyn Fn(usize, &mut Wit)) -> Option<Block> {
        let p = &self.p;
        let mut tx = Tx { expiry: p.expiry(self.ch.tip() / p.e + 1), parts: pl.iter().map(|q| q.part(p)).collect(), ..Default::default() };
        ft(&mut tx);
        let mut b = self.empty(vec![]);
        b.txs.push(tx.encode(p));
        for (i, q) in pl.iter().enumerate() {
            let mut w = q.wit(p, &tx, i, if q.pol == self.me.pol() { &self.me } else { &self.other }.sign(&q.msg(p, &tx)));
            fw(i, &mut w);
            b.evidence.push((vec![i as u32], proved(p, &w)?));
        }
        Some(b)
    }
    fn wins(&mut self, pl: &[Plan], ft: &dyn Fn(&mut Tx), fw: &dyn Fn(usize, &mut Wit)) -> bool { self.block(pl, ft, fw).is_some_and(|b| self.ch.apply(&Ideal, &b).is_ok()) }
    fn spends(&mut self, ins: Vec<InW>, outs: &[(u64, u64)]) -> bool { let pl = self.plan(ins, outs); self.wins(&[pl], &|_| (), &|_, _| ()) }
    /// two parts, each with its own range
    fn two(&mut self, a: (Vec<InW>, u64), b: (Vec<InW>, u64)) -> [Plan; 2] { let (x, y) = (self.plan(a.0, &[(0, a.1)]), self.plan(b.0, &[(0, b.1)])); [x, Plan { lo: 1, hi: 1, ..y }] }
}
fn coin(r: &mut Rng, pol: Dg, a: u64, v: u64) -> Coin { let nk = r.dg(); Coin { note: Note { a, v, rcm: r.dg(), pk: pk(&nk, &pol), sp: Z }, nk, pol, ..Default::default() } }
fn checkpoint(w: InW) -> InW { InW { spend: 0, ..w } }
fn after(w: InW, c: u64) -> InW { InW { prev: 1, c, ..w } }
fn mix(b: u64, x: &[u64], y: &[u64]) -> Vec<u64> { x.iter().zip(y).map(|(p, q)| p ^ kmul(b, p ^ q)).collect() }
/// what the circuit selects between: an era's identifier without its top four bytes, and its PRF word
fn id(mk: &Dg, t: u64) -> Vec<u64> { let o = prf(mk, t, 0); vec![o[3] & 0xffff_ffff, o[2], o[1], o[0], t] }
fn labelled(mut k: Vec<u64>, mk: &Dg, r: &Rec) -> Key { k[0] ^= prf(mk, r.t, 0)[0] << 32; k[..4].try_into().unwrap() }

fn run(attacks: &[(&[&str], u64, &dyn Fn(&mut World) -> bool)]) {
    for (names, blocks, f) in attacks {
        let go = |off: &[&str]| { let mut w = World::new(*blocks); let r = without(off, || f(&mut w)); set_hints(vec![]); r };
        assert!(go(names), "{names:?}: other checks stop it too");
        for n in *names { assert!(!go(&names.iter().copied().filter(|x| x != n).collect::<Vec<_>>()), "{n} must stop it"); }
    }
}

#[test] fn notes_that_do_not_exist() { run(&[
    (&["in.incl"], 22, &|w| { let x = w.invented(); w.spends(vec![x], &[(0, V)]) }),
    (&["in.spend.real"], 22, &|w| { let x = InW { real: 0, ..w.invented() }; w.spends(vec![x], &[(0, V)]) }),
    (&["in.port.flag", "in.port.ck"], 22, &|w| { let x = after(w.invented(), w.f()); w.spends(vec![x], &[(0, V)]) }),
    (&["in.prev.ckpt"], 22, &|w| { let x = w.invented(); w.spends(vec![InW { real: 0, spend: 0, ..x.clone() }, after(x, w.f())], &[(0, V)]) }),
    (&["in.prev.mk"], 22, &|w| { let x = after(w.invented(), w.f()); w.spends(vec![checkpoint(w.honest(&w.own[0])), x], &[(0, V)]) }),
    (&["in.port.ck"], 22, &|w| { let x = after(w.invented(), w.f()); let mut pl = w.two((vec![w.honest(&w.own[0]), checkpoint(w.honest(&w.own[1]))], V), (vec![x], V)); pl[0].export = true; w.wins(&pl, &|_| (), &|_, _| ()) }),
    (&["port.ckpt"], 22, &|w| { let x = w.invented(); let mut pl = w.two((vec![w.honest(&w.own[0]), InW { real: 0, spend: 0, ..x.clone() }], V), (vec![after(x, w.f())], V)); pl[0].export = true; w.wins(&pl, &|_| (), &|_, _| ()) }),
    (&["port.ck"], 22, &|w| { let x = w.invented(); let s = x.ck_out(); let mut pl = w.two((vec![w.honest(&w.own[0]), checkpoint(w.honest(&w.own[1]))], V), (vec![after(x, w.f())], V)); pl[0].export = true; w.wins(&pl, &|t| t.parts[0].port = Some(s), &|_, _| ()) }),
    // a checkpoint string for it enters the forest, and a later block spends from there
    (&["out.ck.mode"], 17, &|w| { let x = w.invented(); let mut pl = w.plan(vec![w.honest(&w.own[0]), InW { real: 0, spend: 0, ..x.clone() }], &[(0, V)]); pl.outs[1].0.is_ck = 1;
        if !w.wins(&[pl], &|_| (), &|_, _| ()) { return false; }
        let b = w.empty(vec![]); w.ch.apply(&Ideal, &b).unwrap();
        let c = Coin { ck: Some((x.c2, 0, w.ch.find(&x.ck_out())[0])), ..x.coin() }; w.spends(vec![w.honest(&c)], &[(0, V)]) }),
    (&["sim.preimage"], 22, &|w| { let x = w.invented(); let pl = w.plan(vec![x], &[(0, V)]); let y = w.honest(&w.own[0]); let ok = w.plan(vec![y], &[(0, V)]); let p = w.p.clone();
        let tx = Tx { expiry: p.expiry(w.ch.tip() / p.e + 1), parts: vec![ok.part(&p)], ..Default::default() }; let good = ok.wit(&p, &tx, 0, w.me.sign(&ok.msg(&p, &tx)));
        let mut t = tx.clone(); t.parts = vec![pl.part(&p)]; let d = stmt_hash(&t.stmt_words(&p, &pl.ctx, &t.sighash(&p), 0));
        w.wins(&[pl], &|_| (), &|_, x| *x = Wit { sim: Some(([0; 8], d)), ..good.clone() }) }),
]) }

#[test] fn double_spends() { run(&[
    (&["in.frontier"], 22, &|w| w.spends(vec![w.bare(&w.spent)], &[(0, V)])),
    (&["in.ck.reach"], 22, &|w| { let x = w.bare(&w.spent); w.spends(vec![InW { c2: w.f(), ..checkpoint(x.clone()) }, after(x, w.f())], &[(0, V)]) }),
    (&["in.prev.c"], 22, &|w| { let x = w.bare(&w.spent); w.spends(vec![checkpoint(x.clone()), after(x, w.f())], &[(0, V)]) }),
    (&["in.prev.bit"], 22, &|w| { let x = w.bare(&w.spent); w.spends(vec![checkpoint(w.first_epoch().0), InW { prev: w.f(), c: 1, ..x }], &[(0, V)]) }),
    (&["look.used.bit"], 22, &|w| { let (mut x, i) = w.first_epoch(); x.look[i].used = w.f(); w.spends(vec![x], &[(0, V)]) }),
    (&["look.start"], 22, &|w| { let (mut x, i) = w.again(); x.look[i].used = 0; w.spends(vec![x], &[(0, V)]) }),
    (&["look.lo"], 22, &|w| { let (mut x, i) = w.again(); x.look[i].w = w.beside(&x.recs[i], 0); w.spends(vec![x], &[(0, V)]) }),
    (&["look.hi"], 22, &|w| { let (mut x, i) = w.again(); x.look[i].w = w.beside(&x.recs[i], 1); w.spends(vec![x], &[(0, V)]) }),
    (&["look.root"], 22, &|w| { let (mut x, i) = w.again(); x.look[i].w.keys = [[0; 4], KMAX, KMAX]; x.look[i].w.gap = 0; w.spends(vec![x], &[(0, V)]) }),
    (&["look.gap.bit"], 22, &|w| { let (mut x, i) = w.again(); let (mut a, k) = (w.beside(&x.recs[i], 0), x.recs[i].key(&w.spent.mk()));
        a.gap = (2..=255).find(|g| { let t = mix(*g as u64, &a.keys[..2].concat(), &a.keys[1..].concat()); t[..4] < k[..] && k[..] < t[4..] }).unwrap(); x.look[i].w = a; w.spends(vec![x], &[(0, V)]) }),
    (&["look.era"], 22, &|w| { let (mut x, i) = w.again(); let (mk, r) = (w.spent.mk(), x.recs[i]); (x.eras[1], x.look[i].era) = (9, 1); x.look[i].w = w.absent(&r, &labelled(id(&mk, eid(9)), &mk, &r)).unwrap(); w.spends(vec![x], &[(0, V)]) }),
    (&["look.inner.bit"], 22, &|w| { let (mut x, i) = w.again(); let (mk, r) = (w.spent.mk(), x.recs[i]); let b = kmul(r.tid, kinv(eid(9))); (x.eras[1], x.look[i].era, x.look[i].inner) = (9, 1, b);
        let k = mix(b, &mkkey(&prf(&mk, r.t, 0), None), &labelled(id(&mk, eid(9)), &mk, &r)); x.look[i].w = w.absent(&r, &k.try_into().unwrap()).unwrap(); w.spends(vec![x], &[(0, V)]) }),
    // both identifier words are for other eras, and each used tile gets a mixture of them
    (&["look.era.bit"], 22, &|w| { let (mut x, _) = w.again(); let mk = w.spent.mk(); x.eras = [8, 9]; let b = kmul(eid(8) ^ eid(0), kinv(eid(8) ^ eid(9)));
        for i in 0..4 { if x.look[i].used == 1 { let r = x.recs[i]; x.look[i].era = b; x.look[i].w = w.absent(&r, &labelled(mix(b, &id(&mk, eid(8)), &id(&mk, eid(9))), &mk, &r)).unwrap(); } } w.spends(vec![x], &[(0, V)]) }),
    // an era's tile read as an inner one, under the identifier word 0
    (&["in.era.tag"], 30, &|w| { let (mut x, i) = w.again(); let (mk, r) = (w.spent.mk(), x.recs[i]); assert!(r.tid == 0 && x.look.iter().filter(|l| l.used == 1).count() == 1);
        x.look[i].inner = 1; x.look[i].w = w.absent(&r, &labelled(id(&mk, 0), &mk, &r)).unwrap(); set_hints(vec![("in.era.tag", vec![0])]); w.spends(vec![x], &[(0, V)]) }),
    (&["in.cover.root"], 22, &|w| { let x = empty_tile(w, 1); w.spends(vec![x], &[(0, V)]) }),
    (&["look.cover"], 22, &|w| { let x = empty_tile(w, 0); w.spends(vec![x], &[(0, V)]) }),
    // a first spend under a false entry, and then a second one
    (&["entry.id"], 7, &|w| twice(w, 0, &|e| e.id[0] ^= 1)),
    (&["entry.labels"], 7, &|w| twice(w, 14, &|e| for l in &mut e.lab { *l ^= 1 << 31; })),
    (&["entry.bridge"], 24, &|w| twice(w, 0, &|e| e.bridge[0] ^= 1)),
]) }
fn empty_tile(w: &mut World, cover: u64) -> InW { let (mut x, i) = w.again(); let r = x.recs[i]; let t = Tile::build(&w.p, &w.p.node(r.b), r.a, r.b, vec![]);
    x.recs[i] = t.rec; x.look[i].w = t.serve(0, 0).open(&w.p, &t.rec, 0, 0, &r.key(&w.spent.mk())).unwrap().unwrap(); x.cover = cover; x }
fn twice(w: &mut World, wait: usize, f: &dyn Fn(&mut Entry)) -> bool {
    let pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V)]);
    if !w.wins(&[pl], &|t| f(&mut t.parts[0].entries[0]), &|_, _| ()) { return false; }
    for _ in 0..wait { let b = w.empty(vec![]); w.ch.apply(&Ideal, &b).unwrap(); }
    w.spends(vec![w.honest(&w.own[0])], &[(0, V)])
}

#[test] fn value_from_nothing() { run(&[
    (&["balance.0"], 22, &|w| w.spends(vec![w.honest(&w.own[0])], &[(0, V + 1)])),
    (&["balance.1"], 22, &|w| w.spends(vec![w.honest(&w.own[0])], &[(0, V), (7, 1)])),
    (&["out.range"], 22, &|w| w.spends(vec![w.honest(&w.own[0])], &[(0, V + 1), (0, !0)])),
    (&["out.cm"], 22, &|w| { let pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V), (0, 1)]); w.wins(&[pl], &|_| (), &|_, x| x.outs[1].note.v = 0) }),
    (&["in.asset"], 22, &|w| w.spends(vec![InW { coord: 0, ..w.honest(&w.own[2]) }], &[(0, V)])),
    (&["out.asset"], 22, &|w| { let mut pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V - 1), (7, 1)]); pl.outs[1].0.coord = 0; w.wins(&[pl], &|_| (), &|_, _| ()) }),
    (&["out.fee.asset"], 22, &|w| w.spends(vec![w.honest(&w.own[0])], &[(7, V)])),
    (&["in.mint.a0"], 20, &|w| { let mut c = coin(&mut w.r, w.me.pol(), 7, 0); for m in [vec![(c.note.cm(), [0; 16], V)], vec![]] { let b = w.empty(m); w.ch.apply(&Ideal, &b).unwrap(); }
        c.pos = w.ch.find(&c.note.cm())[0]; w.spends(vec![w.honest(&w.own[0]), w.honest(&c)], &[(0, V), (7, V)]) }),
    // coordinate 3 counts the value twice in one sum and three times, without carries, in the other
    (&["in.coord.bit"], 22, &|w| { let mut pl = w.plan(vec![InW { coord: 3, ..w.honest(&w.own[0]) }], &[(0, 2 * V), (0, kmul(3, V))]); pl.outs[1].0.coord = 1; w.wins(&[pl], &|_| (), &|_, _| ()) }),
    // outputs of V and V - 1 that count as V and -V in one sum, and as 0 and -1 in the other
    (&["out.coord.bit"], 22, &|w| { let mut pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V + 1), (0, V), (0, V - 1), (0, 0)]); (pl.outs[1].0.coord, pl.outs[2].0.coord) = (1, kmul(V.wrapping_neg(), kinv(V - 1))); w.wins(&[pl], &|_| (), &|_, _| ()) }),
    // the selector 2 doubles the value, and mixes the note key with the dummy key
    (&["in.spend.bit"], 22, &|w| { let (c, p) = (w.own[0].clone(), w.p.clone()); let pl = w.plan(vec![InW { spend: 2, ..w.honest(&c) }], &[(0, 2 * V)]);
        let e = hchain("E", D_E, &[&[0, 2, 2, 0xf8, 0, 0, 2][..], &pl.theta, &pl.pol, &c.lam().map(|x| kmul(2, x)), &Z].concat()); let (w0, ep) = (ladder(e, 3, 0), pl.ctx.h / p.e);
        let keys = [mix(2, &dummy(&pl.theta, &w0, 0), &c.mk()).try_into().unwrap(), dummy(&pl.theta, &w0, 1)];
        w.wins(&[pl], &|t| (t.parts[0].w, t.parts[0].entries) = (ladder(e, 3, 1), keys.map(|k| publish(&p, &k, ep)).into()), &|_, _| ()) }),
    (&["link.in.off"], 22, &|w| { let pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V + 1)]); w.wins(&[pl], &|_| (), &|_, x| x.link[0].u[0] += 1) }),
    (&["link.out.off"], 22, &|w| { let pl = w.plan(vec![w.honest(&w.own[0])], &[(0, V + 1)]); w.wins(&[pl], &|_| (), &|_, x| x.link[1].u[0] -= 1) }),
    (&["link.in"], 22, &|w| { let pl = linked(w, V - 1, V + 2); w.wins(&pl, &|_| (), &|i, x| x.link[0].u[0] += i as u64) }),
    (&["link.out"], 22, &|w| { let pl = linked(w, V, V + 1); w.wins(&pl, &|_| (), &|i, x| x.link[1].u[0] -= 1 - i as u64) }),
    // part 0 reads its link-out flag as zero
    (&["flags.sum"], 22, &|w| flags(w, vec![0, 0, 0, 0, 1])),
    (&["flags.bit"], 22, &|w| flags(w, vec![0, 0, kinv(2), 0, 1])),
]) }
/// part 0 passes one unit to part 1
fn linked(w: &mut World, a: u64, b: u64) -> [Plan; 2] { let l = Some(Link::new([5; 4], 0, [1, 0])); let mut pl = w.two((vec![w.honest(&w.own[0])], a), (vec![w.honest(&w.own[1])], b)); (pl[0].link[1], pl[1].link[0]) = (l, l); pl }
fn flags(w: &mut World, b: Vec<u64>) -> bool { let pl = linked(w, V, V + 1); w.wins(&pl, &|_| (), &|i, x| if i == 0 { x.link[1] = Link::default(); set_hints(vec![("flags.sum", b.clone())]) } else { set_hints(vec![]) }) }

#[test] fn spends_without_approval() { run(&[
    (&["in.pol"], 22, &|w| w.spends(vec![w.honest(&w.theirs[0])], &[(0, V)])),
    // the owner signs for one part, and the other part borrows that signature
    (&["range.hi"], 22, &|w| { let mut pl = w.two((vec![w.honest(&w.theirs[0])], V), (vec![w.honest(&w.theirs[1])], V)); for q in &mut pl { (q.pol, q.lo, q.hi) = (w.other.pol(), 0, 0); } w.wins(&pl, &|_| (), &|_, _| ()) }),
    (&["range.lo"], 22, &|w| { let mut pl = w.two((vec![w.honest(&w.theirs[0])], V), (vec![w.honest(&w.theirs[1])], V)); for q in &mut pl { (q.pol, q.lo, q.hi) = (w.other.pol(), 1, 1); } w.wins(&pl, &|_| (), &|_, _| ()) }),
    // the owner approves a spend of one note, and the proof spends another
    (&["ladder"], 22, &|w| { let mut pl = w.plan(vec![w.honest(&w.theirs[0])], &[(0, V)]); pl.pol = w.other.pol(); let (x, e) = (w.honest(&w.theirs[1]), publish(&w.p, &w.theirs[1].mk(), pl.ctx.h / w.p.e));
        w.wins(&[pl], &|t| t.parts[0].entries[0] = e, &|_, y| y.ins[0] = x.clone()) }),
    // a fee above the change
    (&["cap.covered"], 22, &|w| w.spends(vec![w.honest(&w.own[0])], &[(0, 2999), (0, V - 2999)])),
]) }
