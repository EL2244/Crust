//! A wallet that applies the rules outside the circuit and collects the witness.
use crate::{
    hash::*,
    ledger::*,
    relation::*,
    rules::{Half, LongWit, Op, RunWit, ShortWit},
    swap, *,
};
use auth::{hypertree::MAIN, Fw, Single};

pub struct Keys {
    seed: Dg,
    tree: Tree,
    pub signer: Single,
    pub first: u64,
    pub asset: u64,
    pub a: Dg,
}
impl Keys {
    pub fn new(seed: Dg, first: u64, asset: u64) -> Keys {
        let tree = Tree::ternary(KEYTREE, KEYS, Z, (0..729).map(|i| (i, chain(NK, &Self::derive(&seed, i)))).collect());
        let signer = Single::new(seed, 0, Fw { g: &MAIN, set: 0, twice: false });
        let a = chain(ACCT, &cat(&[&tree.root(), &chain(POL, &[signer.key.ak; 2].concat()), &[first, asset]]));
        Keys { seed, tree, signer, first, asset, a }
    }
    fn derive(seed: &Dg, i: u64) -> Dg {
        base::prf(seed, 1, i)
    }
    /// The key of epoch e, from the key of a given interval.
    pub fn mk_from(&self, l: &Ledger, interval: u64, e: u64) -> Dg {
        epoch_key(&chain(KAPPA, &[Self::derive(&self.seed, interval), self.a].concat()), &l.epochs[e as usize].beta, e)
    }
    fn mk(&self, l: &Ledger, e: u64) -> Dg {
        self.mk_from(l, e / 16, e)
    }
    pub fn tag(&self, l: &Ledger, e: u64, n: u64, child: u64) -> Dg {
        tag(&self.mk(l, e), e, n, child)
    }
    pub fn address(&self) -> (Dg, Dg) {
        let d = base::prf(&self.seed, 2, 0);
        (d, address(&d, &self.a))
    }
    fn wit(&self, intervals: &[u64]) -> AccountWit {
        AccountWit {
            root: self.tree.root(),
            ak: [self.signer.key.ak; 2],
            first: self.first,
            asset: self.asset,
            keys: intervals.iter().map(|i| (Self::derive(&self.seed, *i), *i, self.tree.path(*i, three))).collect(),
        }
    }
}
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Fact {
    pub from: u64,
    pub e: u64,
    pub n: u64,
    /// epoch, counter, k, B, settled
    pub hold: [u64; 5],
    pub debit: [u64; 2],
    pub credit: [u64; 2],
    pub p: [u64; 2],
    pub q: [u64; 2],
}
impl Fact {
    pub fn words(&self, a: &Dg) -> Vec<u64> {
        let h = self.hold;
        cat(&[
            a,
            &[self.from, self.e << 48 | self.n, h[0] << 48 | h[1], h[3] | h[2] << 48 | h[4] << 56],
            &self.debit,
            &self.credit,
            &self.p,
            &self.q,
        ])
    }
}
#[derive(Clone, Copy, Default)]
pub struct Note {
    pub value: u64,
    pub asset: u64,
    pub rcm: Dg,
    pub pk: Dg,
}
impl Note {
    pub fn cm(&self) -> Dg {
        note(self.value, self.asset, &self.rcm, &self.pk)
    }
}
#[derive(Clone)]
pub enum Out {
    Note(Note, Option<(Dg, Place)>),
    Fact(Dg),
    Port,
    Carrier,
    Leg,
}
#[derive(Clone, Default)]
pub struct Spend {
    pub amount: u64,
    pub bit: u64,
    pub kcode: u64,
    pub j: u64,
    pub level: u64,
    pub public: u64,
    pub child: Option<u64>,
    pub use_back: bool,
    pub outs: Vec<Out>,
    pub received: Option<Note>,
    pub bd: Dg,
    /// first, last, and the effects of the unit's other parts before and after
    pub unit: Option<(Vec<Dg>, Vec<Dg>)>,
    pub last: Option<Place>,
    /// by default the fee, the current epoch, and a Settle if the child is the next one
    pub cap: Option<u64>,
    pub expiry: Option<u64>,
    pub advance: Option<bool>,
}

pub struct Prover<'a> {
    pub l: &'a Ledger,
    pub k: &'a Keys,
    pub intervals: Vec<u64>,
    pub height: u64,
    pub f: Fact,
    pub w: Wit,
    pub port: Dg,
}
impl<'a> Prover<'a> {
    /// Init at slot (e, n); the anchor is the ledger as it stands, at the given height within its last epoch.
    pub fn new(l: &'a Ledger, k: &'a Keys, intervals: &[u64], block: u64, e: u64, n: u64) -> Prover<'a> {
        let w = Wit {
            roots: l.roots(),
            epoch: l.epoch_words(),
            account: k.wit(intervals),
            init: [e << 48 | n, 0, 0],
            r: [7; 4],
            ..Default::default()
        };
        Prover {
            l,
            k,
            intervals: intervals.to_vec(),
            height: l.now() * 4096 + block,
            f: Fact { from: e << 48 | n, e, n, ..Default::default() },
            w,
            port: Z,
        }
    }
    fn key(&self, e: u64) -> usize {
        self.intervals.iter().position(|i| *i == e / 16).unwrap_or(0)
    }
    fn target(&self, settle: bool) -> (u64, u64, u64) {
        if settle {
            (self.f.hold[0], self.f.hold[1], self.f.hold[4] + 1)
        } else {
            (self.f.e, self.f.n, 0)
        }
    }
    fn push(&mut self, w: LongWit) -> &mut Self {
        self.w.long.push(w);
        self
    }
    pub fn skip(&mut self) -> &mut Self {
        self.push(LongWit::default())
    }
    /// Hit, or Settle of a filed child.
    pub fn filed(&mut self, settle: bool) -> &mut Self {
        let (e, n, c) = self.target(settle);
        let (at, entry) = self.l.find(e, &self.k.tag(self.l, e, n, c)).unwrap();
        self.read(settle, at, entry)
    }
    /// The same step, for the entry at a given place.
    pub fn read(&mut self, settle: bool, at: Place, entry: Entry) -> &mut Self {
        let (e, n, c) = self.target(settle);
        let (nu, ep) = (entry.aux & 0xffff_ffff, &self.l.epochs[e as usize]);
        let pt = decode(entry.rec & LOW48 ^ pad(&self.k.mk(self.l, e), e, n, c, nu));
        let second = pt.bit * self.l.p.swap as u64 * pt.amount;
        let cost = pt.amount - second + phi(entry.rec >> 48 & 63) * ep.unit;
        if settle {
            self.refund(self.f.hold[3] - cost.min(self.f.hold[3]));
            self.f.hold[4] += 1;
        } else {
            self.f.debit[0] += cost + pt.k * pt.budget;
            self.f.debit[1] += second;
            self.f.n += 1;
            if pt.k > 0 {
                self.f.hold = [e, n, pt.k, pt.budget, 0];
            }
        }
        self.push(LongWit {
            op: if settle { Op::Settle } else { Op::Hit },
            key: self.key(e),
            new_hold: !settle && pt.k > 0,
            fresh: [ep.beta.to_vec(), vec![], vec![nu], vec![]],
            path: self.l.forest_path(Where::Debit, at),
            ..Default::default()
        })
    }
    /// Wraps, so that tests can build a witness with an underflow.
    fn refund(&mut self, v: u64) {
        self.f.debit[0] = self.f.debit[0].wrapping_sub(v);
    }
    fn passed(&mut self, settle: bool) {
        if settle {
            self.refund(self.f.hold[3]);
            self.f.hold[4] += 1;
        } else {
            self.f.e += 1;
        }
    }
    /// Miss, or Settle of an absent child, as one step of a work circuit.
    pub fn absent(&mut self, settle: bool) -> &mut Self {
        let (e, n, c) = self.target(settle);
        let (free_leaf, upper, path) = self.l.absence(e, &self.k.tag(self.l, e, n, c));
        self.passed(settle);
        self.push(LongWit {
            op: if settle { Op::SettleAbsent } else { Op::Miss },
            key: self.key(e),
            fresh: [self.l.epochs[e as usize].beta.to_vec(), vec![], vec![], vec![]],
            free_leaf,
            upper,
            path,
            ..Default::default()
        })
    }
    /// A run of short steps under directory leaf 'leaf'; true stands for a Settle.
    pub fn run(&mut self, which: usize, leaf: u64, steps: &[bool]) -> &mut Self {
        let mut w = RunWit { start: nil(), path: self.l.dir_path(leaf), ..Default::default() };
        for r in 0..7 {
            let (e, root, beta) = self.l.record(leaf, r);
            w.records[r] = (e, root, beta, self.intervals.iter().position(|i| *i == e / 16));
        }
        for (i, settle) in steps.iter().enumerate() {
            let (e, n, c) = self.target(*settle);
            let (leaf_keys, upper, path) = self.l.gap(e, &self.k.tag(self.l, e, n, c));
            w.steps[i] =
                ShortWit { miss: !settle, settle: *settle, record: (e + 6 - leaf) as usize, upper, leaf: leaf_keys, path };
            self.passed(*settle);
        }
        self.w.runs[which] = w;
        self
    }
    fn sigma_index(&self, at: Place) -> Vec<u64> {
        cat(&[&self.l.batch(at).sigma, &[at.3]])
    }
    pub fn claim(&mut self, at: Place, n: &Note) -> &mut Self {
        let c = &mut self.f.credit[(n.asset != 0) as usize];
        *c = c.wrapping_add(n.value);
        self.f.p[1] = self.l.position(at) + 1;
        self.push(LongWit {
            op: Op::Claim,
            second_asset: n.asset != 0,
            fresh: [self.k.address().0.to_vec(), n.rcm.to_vec(), vec![n.value, n.asset], self.sigma_index(at)],
            path: self.l.forest_path(Where::Credit, at),
            ..Default::default()
        })
    }
    /// Load, from a state word, a credit word or (at = None) the port, and Join.
    pub fn load(&mut self, at: Option<(Where, Place)>, r: Dg, o: &Fact, walk: Half, credits: Half) -> &mut Self {
        let (words, f, new_hold) = (o.words(&self.k.a), &mut self.f, walk == Half::Loaded);
        let join = |h: Half, own: [u64; 2], other: [u64; 2]| match h {
            Half::Own => own,
            Half::Loaded => other,
            _ => [own[0] + other[0], own[1] + other[1]],
        };
        let range = |h: Half, own: [u64; 2], other: [u64; 2]| match h {
            Half::Own => own,
            Half::Loaded => other,
            Half::OwnFirst => [own[0], other[1]],
            Half::LoadedFirst => [other[0], own[1]],
        };
        (f.debit, f.credit, f.p, f.q) =
            (join(walk, f.debit, o.debit), join(credits, f.credit, o.credit), range(credits, f.p, o.p), range(credits, f.q, o.q));
        if matches!(walk, Half::Loaded | Half::LoadedFirst) {
            f.from = o.from;
        }
        if matches!(walk, Half::Loaded | Half::OwnFirst) {
            (f.e, f.n) = (o.e, o.n);
        }
        if new_hold {
            f.hold = o.hold;
        }
        let mut w = LongWit {
            op: Op::LoadPort,
            walk,
            credits,
            new_hold,
            fresh: [words[4..8].to_vec(), words[8..].to_vec(), r.to_vec(), vec![]],
            ..Default::default()
        };
        match at {
            None => self.port = commit(&r, &words),
            Some((tree, at)) => {
                w.op = if tree == Where::State { Op::LoadState } else { Op::LoadCredit };
                w.fresh[3] = self.sigma_index(at);
                w.path = self.l.forest_path(tree, at);
                w.mask = self.l.batch(at).mask_wit(at.3);
            }
        }
        self.push(w)
    }
    /// The last long step as a leg claim; 'counted' is the asset and value that the status gives.
    pub fn leg_claim(&mut self, at: Place, salt: Dg, counted: (u64, u64), s: swap::Wit) -> &mut Self {
        self.f.credit[(counted.0 != 0) as usize] += counted.1;
        self.f.q[1] = self.l.position(at) + 1;
        self.w.swap = s;
        self.push(LongWit {
            op: Op::LegClaim,
            fresh: [salt.to_vec(), vec![], vec![], self.sigma_index(at)],
            path: self.l.forest_path(Where::Credit, at),
            ..Default::default()
        })
    }
    fn head(&self, mode: u64, omega: u64, flags: u64) -> Vec<u64> {
        let mut x = vec![0; 48 + 8 * (omega as usize / 2)];
        x[0] = mode << 8 | omega << 16 | flags << 24 | self.height << 32;
        x[4..8].copy_from_slice(&chain(EP, &self.w.epoch));
        x[8..12].copy_from_slice(&chain(AN, &cat(&[&self.w.roots.concat(), &[self.height]])));
        x[20..24].copy_from_slice(&self.port);
        x
    }
    pub fn work(&mut self) -> Wit {
        let mut x = self.head(WORK, 0, 0);
        x[16..20].copy_from_slice(&commit(&self.w.r, &self.f.words(&self.k.a)));
        Wit { x, ..self.w.clone() }
    }
    fn outputs(&self, x: &mut [u64], w: &mut Wit, s: &Spend) -> Vec<u64> {
        let mut effect = vec![];
        for (o, out) in s.outs.iter().enumerate() {
            let (mut ow, fact) = (OutWit::default(), self.f.words(&self.k.a));
            let (z, code) = match out {
                Out::Note(n, c) => {
                    (ow.open, ow.value) = ([n.rcm, n.pk].concat(), n.value);
                    if let Some((zc, at)) = c {
                        (ow.carrier, ow.carrier_epoch, ow.sigma_index, ow.path) =
                            (*zc, at.0, self.sigma_index(*at), self.l.forest_path(Where::Credit, *at));
                    }
                    (n.cm(), 0)
                }
                Out::Fact(r) => {
                    (ow.kind, ow.open) = (Kind::Fact, r.to_vec());
                    (commit(r, &fact), 1)
                }
                Out::Port => {
                    ow.kind = Kind::Port;
                    (self.port, 1)
                }
                Out::Carrier => {
                    ow.kind = Kind::Carrier;
                    (chain(CAR, &s.bd), 2)
                }
                Out::Leg => {
                    let d = w.swap.leg.as_ref().unwrap();
                    ow.kind = Kind::Leg;
                    if let Some(at) = s.last {
                        (ow.sigma_index, ow.path) = (self.sigma_index(at), self.l.forest_path(Where::Credit, at));
                    }
                    (leg_note(&d.words, d.side), 3)
                }
            };
            let at = if o == 0 { 36 } else { 44 + 4 * o };
            x[at..at + 4].copy_from_slice(&z);
            effect.extend(cat(&[&if code == 1 { Z } else { z }, &ow.carrier, &[ow.carrier_epoch | code << 16]]));
            w.outs.push(ow);
        }
        x[32..36].copy_from_slice(&s.bd);
        effect
    }
    pub fn fund(&mut self, s: &Spend) -> Wit {
        let late = self.height % 4096 >= 64;
        let (mut x, mut w) = (self.head(FUND, s.outs.len() as u64, 3 | 4 | 8 | (!late as u64) << 4), self.w.clone());
        let effect = self.outputs(&mut x, &mut w, s);
        (w.expiry, x[1]) = (self.l.now(), s.public);
        let eff = chain(EFF, &cat(&[&[x[0] & 0xff_ffff, 0, 0, w.expiry], &w.salt, &s.bd, &effect]));
        x[28..32].copy_from_slice(&eff);
        Wit { x, ..w }
    }
    /// Returns the witness and the effect digest. The fact becomes the one after the spend.
    pub fn pay(&mut self, s: &Spend) -> (Wit, Dg) {
        let (e, late) = (self.l.now(), self.height % 4096 >= 64);
        let flags = s.unit.as_ref().map_or(3, |u| u.0.is_empty() as u64 | (u.1.is_empty() as u64) << 1)
            | ((s.public > 0) as u64) << 3
            | (!late as u64) << 4;
        let (mut x, mut w) = (self.head(PAY, s.outs.len() as u64, flags), self.w.clone());
        let (n, code) = s.child.map_or((self.f.n, 0), |c| (self.f.hold[1], c + 1));
        let (pt, fee) = (encode(s.amount, s.bit, s.kcode, s.j), phi(s.level) * self.l.epochs[e as usize].unit);
        let plain = decode(pt);
        if s.use_back {
            x[2] = self.k.tag(self.l, e - 1, n, 0)[3] & self.l.p.back;
        }
        (w.child, w.advance, w.use_back, w.new_hold, w.keys) = (
            s.child,
            s.advance.unwrap_or(s.child == Some(self.f.hold[4])),
            s.use_back,
            plain.k > 0,
            [self.key(e), self.key(self.f.e)],
        );
        let cost = fee + (1 - s.bit) * s.amount;
        if s.child.is_none() {
            self.f.debit[0] += cost + plain.k * plain.budget;
            self.f.debit[1] += s.bit * s.amount;
            (self.f.e, self.f.n) = (e, n + 1);
        } else if w.advance {
            self.refund(self.f.hold[3] - cost);
            self.f.hold[4] += 1;
        }
        if w.new_hold {
            self.f.hold = [e, n, plain.k, plain.budget, 0];
        }
        (x[1], x[3]) = (s.public, pt ^ pad(&self.k.mk(self.l, e), e, n, code, s.bd[0] & 0xffff_ffff) | s.level << 48);
        x[12..16].copy_from_slice(&self.k.tag(self.l, e, n, code));
        x[16..20].copy_from_slice(&commit(&w.r, &self.f.words(&self.k.a)));
        if let Some(r) = &s.received {
            x[40..44].copy_from_slice(&r.cm());
            w.received = cat(&[&self.k.address().0, &r.rcm, &[r.value]]);
        }
        let effect = self.outputs(&mut x, &mut w, s);
        (w.cap, w.expiry) = (s.cap.unwrap_or(fee), s.expiry.unwrap_or(e));
        let eff = chain(EFF, &cat(&[&[x[0] & 0xff_ffff, pt, w.cap, w.expiry], &w.salt, &s.bd, &effect]));
        let group = s
            .unit
            .as_ref()
            .map_or(Z, |u| u.0.iter().chain([&eff]).chain(&u.1).fold(nil(), |g, f| hw(app(GRP, 0), &[g, *f].concat())));
        if s.unit.is_some() {
            x[24..28].copy_from_slice(&group);
            x[28..32].copy_from_slice(&eff);
        }
        let sig = self.k.signer.walk(&chain(MSG, &cat(&[&self.k.a, &eff, &group, &self.l.branch, &[n, code]])));
        w.sigs = vec![sig.clone(), sig];
        (Wit { x, ..w }, eff)
    }
}
pub fn leg_note(deal: &[u64], side: bool) -> Dg {
    let at = if side { 20 } else { 12 };
    hw(app(CO, side as u64), &cat(&[&Z, &chain(DEAL, deal), &deal[at..at + 4]]))
}
