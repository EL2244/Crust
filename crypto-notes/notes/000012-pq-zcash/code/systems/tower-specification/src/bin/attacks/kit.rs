//! A kit for traces against the statements, the rules on the state and the device. Hashes are real. Signatures are
//! ideal: a pair (key, message) counts as signed if the key is the thief's or the victim's device has approved it.
use ledger::archive::Archive;
use ledger::bundle::*;
use ledger::checks::*;
use ledger::device::*;
use ledger::history::*;
use ledger::net::{tag, Net};
use ledger::statement::*;
use ledger::synthetic::Owner;
use ledger::wallet::Note;
use ledger::word::*;
use std::rc::Rc;

pub type Outcome<T = ()> = Result<T, String>;

pub fn named<T>(v: Verdict<T>) -> Outcome<T> {
    v.map_err(|c| format!("{c:?}"))
}

pub fn yes(b: bool) -> Outcome {
    if b { Ok(()) } else { Err("refused".into()) }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Who {
    Victim,
    Thief,
    /// A one-time key of the victim's host.
    OneTime,
}
pub use Who::*;

#[derive(Clone, Copy)]
pub struct Nt {
    pub who: Who,
    pub rcm: W,
    pub psi: W,
    pub v: u64,
}

#[derive(Clone, Copy)]
pub enum Act {
    /// A spend, with theta.
    Sp(Nt, u64),
    /// An output: owner, value, and s, which also serves as rcm.
    Out(Who, u64, u64),
}
pub use Act::*;

/// A group: the account that signs it, its actions and its range.
#[derive(Clone)]
pub struct Ce(pub Who, pub Vec<Act>, pub u64, pub u64);

pub const ALL: u64 = 1 << 20;

pub fn ce(who: Who, acts: &[Act]) -> Ce {
    Ce(who, acts.to_vec(), 0, ALL)
}

#[derive(Clone)]
pub struct Opt {
    pub w: Option<u64>,
    pub cap: u64,
    pub fee: u64,
    pub vbal: i64,
    pub expiry: u64,
    pub id: u64,
    pub transparent: u64,
    pub branch: u64,
    pub change: Option<Who>,
    pub memo: u64,
    /// Edits a witness before its descriptor is computed.
    pub edit: Rc<dyn Fn(usize, &mut VWit)>,
}

impl Default for Opt {
    fn default() -> Self {
        Opt { w: None, cap: 2, fee: 1, vbal: 0, expiry: 0, id: 0, transparent: 0, branch: 1, change: None, memo: 0, edit: Rc::new(|_, _| ()) }
    }
}

pub fn edit(f: impl Fn(usize, &mut VWit) + 'static) -> Opt {
    Opt { edit: Rc::new(f), ..Opt::default() }
}

#[derive(Clone)]
pub struct Tx {
    pub b: Body,
    pub len: u64,
    pub anchor: W,
    pub vs: Vec<(Vec<Lift>, VWit)>,
    pub ss: Vec<SWit>,
    pub groups: Vec<Ce>,
}

impl Tx {
    pub fn body(mut self, f: impl FnOnce(&mut Body)) -> Tx {
        f(&mut self.b);
        self
    }
    pub fn wit(mut self, k: usize, f: impl FnOnce(&mut VWit)) -> Tx {
        f(&mut self.vs[k].1);
        self
    }
}

/// A chain. Time is counted in ticks of a quarter of an epoch, and one block in a tick holds transactions.
#[derive(Clone)]
pub struct Ch {
    pub net: Net,
    pub ar: Archive,
    pub tick: u64,
    owners: Rc<[Owner; 3]>,
    approved: Vec<(W, W)>,
    ids: Vec<W>,
    counter: i128,
    /// The chain at tick 2, from which forks start.
    early: Option<Rc<Ch>>,
}

impl Ch {
    pub fn at(&self, tick: u64) -> u64 {
        tick * self.net.epoch_len() / 4
    }
    pub fn owner(&self, w: Who) -> &Owner {
        &self.owners[w as usize]
    }
    pub fn device(&self, w: Who) -> Device<'_> {
        Device::new(&self.net, &self.owner(w).seeds[0])
    }
    pub fn address(&self, w: Who) -> ledger::wallet::Address {
        self.owner(w).account.address(&self.net, 0)
    }
    pub fn pk(&self, w: Who) -> W {
        self.address(w).pk(&self.net)
    }
    pub fn kappa(&self, w: Who, rcm: u64) -> W {
        self.net.kappa(num(rcm), self.pk(w))
    }
    pub fn note(&self, n: &Nt) -> Note {
        Note { pk: self.pk(n.who), psi: n.psi, rcm: n.rcm, v: n.v }
    }
    pub fn cm(&self, n: &Nt) -> W {
        self.note(n).cm(&self.net)
    }
    pub fn anchor(&self, tick: u64) -> W {
        self.ar.anchor(self.at(tick)).map_or(ZERO, |a| a.word)
    }

    pub fn to(&self, tick: u64) -> Ch {
        let mut c = self.clone();
        c.ar.extend_to(&self.net, self.at(tick));
        c.tick = c.tick.max(tick);
        c
    }

    fn check_proofs(&self, t: &Tx) -> Outcome {
        let (net, txid) = (&self.net, t.b.head.txid(&self.net));
        for k in 0..t.b.head.descriptors.len() {
            if !net.off(COVER_V) {
                let (lifts, w) = t.vs.get(k).ok_or("coverV")?;
                let anchor = named(unlift(net, t.anchor, lifts))?;
                named(check_v(net, &t.b.v_pub(net, anchor, k), w))?;
            }
            if !net.off(COVER_S) {
                let owed = named(check_s(net, &t.b.head.s_pub(txid, k), t.ss.get(k).ok_or("coverS")?))?;
                let victim = self.owner(Victim).quorum.members[0].0;
                if !owed.iter().all(|x| x.0 != victim || self.approved.contains(x)) {
                    return Err("sSig".into());
                }
            }
        }
        Ok(())
    }

    /// The block of this tick. The transparent pool is reduced to single-use identifiers and the counter.
    pub fn add_with(&self, ts: &[Tx], mints: &[Mint]) -> Outcome<Ch> {
        let (mut c, net) = (self.clone(), &self.net);
        named(net.need(MINT, mints.iter().all(|m| m.v <= net.p.max)))?;
        for t in ts {
            let (id, vbal) = (t.b.head.id, t.b.head.vbal as i64 as i128);
            named(net.need(LN_ONCE, !c.ids.contains(&id)))?;
            named(net.need(LN_FUND, 0 <= vbal || id != ZERO))?;
            named(net.need(LN_POOL, vbal + t.b.fee as i128 <= c.counter))?;
            c.counter -= vbal + t.b.fee as i128;
            c.ids.extend(Some(id).filter(|i| *i != ZERO));
        }
        let stamp = Stamp { bodies: ts.iter().map(|t| t.b.clone()).collect(), anchors: ts.iter().map(|t| t.len).collect(), evidence: vec![] };
        let block = Block { stamps: vec![stamp], mints: mints.to_vec() };
        let done = named(c.ar.state.apply_with(net, &block, |s, i, len| s.anchor(len).is_some_and(|a| a.word == ts[i].anchor)))?;
        c.ar.file(net, &block, done);
        for m in mints {
            named(net.need(LN_ONCE, !c.ids.contains(&m.id)))?;
            c.ids.push(m.id);
            c.counter += m.v as i128;
        }
        ts.iter().try_for_each(|t| self.check_proofs(t))?;
        Ok(c.to(self.tick + 1))
    }
    pub fn add(&self, ts: &[Tx]) -> Outcome<Ch> {
        self.add_with(ts, &[])
    }
    /// The last step of a trace: is the transaction taken?
    pub fn fin(&self, t: Tx) -> Outcome {
        self.add(&[t]).map(|_| ())
    }

    pub fn no_history(&self) -> History {
        History::build(&self.net, 0, &vec![(false, ZERO, 0); self.net.p.c], |_| unreachable!()).unwrap()
    }

    /// A bundle of honest shape at the anchor of this tick. Groups but the last are filled with outputs of value 0.
    pub fn mk(&self, tick: u64, groups: &[Ce], q: &Opt) -> Tx {
        let (net, len, count) = (&self.net, self.at(tick), groups.len());
        let mut groups = groups.to_vec();
        for (k, g) in groups.iter_mut().enumerate().take(count - 1) {
            let fill = (g.1.len()..net.p.c).map(|i| Out(g.0, 0, 1_000_000 + (k * 64 + i) as u64 + 1000 * q.id));
            g.1.extend(fill.collect::<Vec<Act>>());
        }
        let an = *self.ar.anchor(len).expect("a recent anchor");
        let e = net.ep(len);
        let all: Vec<Act> = groups.iter().flat_map(|g| g.1.clone()).collect();
        let head = Head {
            n: all.len() as u64, descriptors: vec![], vbal: q.vbal as u64, branch: q.branch, expiry: q.expiry, id: num(q.id),
            transparent: num(q.transparent), memo: vec![num(q.memo)],
        };
        let first_spend = all.iter().find_map(|a| if let Sp(x, _) = a { Some(self.cm(x)) } else { None });
        let ground = first_spend.unwrap_or(head.u(net));
        let rho = net.h(tag::RHO, &[num(9), ground]);
        let value = |s: u64, a: &Act| match a {
            Sp(x, _) => s.wrapping_add(x.v),
            Out(_, v, _) => s.wrapping_sub(*v),
        };
        let left = all.iter().fold(0, value).wrapping_sub(q.vbal as u64);
        let mut prev = Opening { sigma: 77, ..Opening::default() };
        let (mut vs, mut ss, mut pairs, mut descriptors, mut grounded) = (vec![], vec![], vec![], vec![], false);
        for (k, g) in groups.iter().enumerate() {
            let own = self.address(g.0);
            let blank = Position {
                spend: false, by_cm: false, virt: false, v: 0, ak: own.ak(net), x: ZERO, theta: ZERO, f: ZERO, t: ZERO,
                path: vec![(false, ZERO); net.p.d_i + net.p.d_h], row: net.blank_row(),
            };
            let mut pos: Vec<Position> = vec![];
            for a in &g.1 {
                pos.push(match *a {
                    Sp(y, theta) => {
                        let (k, by_cm) = (self.address(y.who), !std::mem::replace(&mut grounded, true));
                        let path = self.ar.path(net, len, &self.cm(&y)).unwrap_or(blank.path.clone());
                        Position { spend: true, by_cm, v: y.v, ak: k.ak(net), x: k.nk, theta: num(theta), f: y.psi, t: y.rcm, path, ..blank.clone() }
                    }
                    Out(who, v, s) => Position { v, x: num(s), theta: num(3), f: self.kappa(who, s), ..blank.clone() },
                });
            }
            pos.resize(net.p.c, blank);
            let keyed: Vec<Keyed> = pos.iter().map(|p| p.keyed(net, true)).collect();
            let last = k + 1 == count;
            let mut w = VWit {
                e, rt: an.rt, hist: an.hist, span: an.span, gamma: net.gamma(ZERO, g.2, g.3), rho, tau: num(9), ground,
                new: k == 0, by_u: k == 0 && first_spend.is_none(), e_max: 99, pos, prev,
                kappa_chg: self.kappa(q.change.unwrap_or(g.0), 99), w: if last { q.w.unwrap_or(left) } else { 0 },
                feemax: if last { q.cap } else { 0 }, history: self.ar.history(net, len, &keyed).unwrap_or(self.no_history()),
            };
            (q.edit)(k, &mut w);
            let x = VPub {
                anchor: ZERO, first: k == 0, last, has_u: false, prev: ZERO, a: ZERO, u: ZERO,
                pairs: (0..net.p.c).map(|i| (i < g.1.len(), ZERO, ZERO)).collect(),
                vbal: if k == 0 { q.vbal as u64 } else { 0 }, fee: 0, cm_chg: ZERO, e,
            };
            prev = w.opening(net, &x);
            descriptors.push(prev.descriptor(net));
            pairs.extend(w.pos.iter().take(g.1.len()).map(|p| p.pair(net, w.rho, w.e)));
            let auth = self.owner(g.0).quorum.rows(net, &[0]);
            ss.push(SWit { avk: own.avk, gamma: w.gamma, rest: prev.rest(net), betas: vec![own.beta; net.p.c], lo: g.2, hi: g.3, auth });
            vs.push((vec![], w));
        }
        vs[0].1.prev = Opening { sigma: vs[0].1.prev.sigma, ..prev };
        let last = &vs[count - 1].1;
        let cm_chg = net.cm_change(last.kappa_chg, descriptors[count - 1], last.w.wrapping_sub(q.fee));
        let b = Body { head: Head { descriptors, ..head }, e, pairs, fee: q.fee, cm_chg };
        Tx { b, len, anchor: an.word, vs, ss, groups }
    }

    /// One group: `who` spends n and pays v to the thief.
    pub fn one_as(&self, who: Who, n: Nt, tick: u64, q: &Opt, v: u64) -> Tx {
        self.mk(tick, &[ce(who, &[Sp(n, 0), Out(Thief, v, 0)])], q)
    }
    pub fn one(&self, n: Nt, tick: u64, q: &Opt) -> Tx {
        self.one_as(Thief, n, tick, q, 10)
    }

    /// The victim's signature on t for the range 0..ALL, without the device's checks.
    pub fn sign(&self, t: &Tx) -> Ch {
        let mut c = self.clone();
        c.approved.push((self.owner(Victim).quorum.members[0].0, self.net.msg(t.b.head.txid(&self.net), 0, ALL)));
        c
    }

    /// The request for groups lo..hi of the plan t, listed as `shown`, under the effecting data of `wire`.
    pub fn request(&self, shown: &[Ce], t: &Tx, wire: &Tx, lo: usize, hi: usize, change: Who, one_time: Option<Who>) -> Request {
        let net = &self.net;
        let group = |k: usize| {
            let w = &t.vs[k].1;
            let o = w.opening(net, &t.b.v_pub(net, ZERO, k));
            let listed = shown[k].1.iter().chain(t.groups[k].1.iter().skip(shown[k].1.len()));
            let action = |(a, p): (&Act, &Position)| match *a {
                Sp(y, theta) => Action { spend: true, note: self.note(&y), theta: num(theta) },
                Out(who, v, s) => {
                    let psi = if p.spend { p.f } else { net.input(I_PSI, p.pair(net, w.rho, 0).1) };
                    Action { spend: false, note: Note { pk: self.pk(who), psi, rcm: num(s), v }, theta: num(3) }
                }
            };
            let fee = (k + 1 == shown.len()).then(|| FeeNote { pk: self.pk(change), rcm: num(99), w: w.w, feemax: w.feemax });
            let betas = vec![self.address(shown[k].0).beta; net.p.c];
            Group { actions: listed.zip(&w.pos).map(action).collect(), betas, zeta: ZERO, rho: w.rho, sigma: o.sigma, e_max: w.e_max, owed: o.owed, fee }
        };
        Request { head: wire.b.head.clone(), lo, groups: (lo..hi).map(group).collect(), one_time: one_time.map(|w| self.address(w).avk) }
    }

    /// The victim's device reviews the request, and the user approves whatever passes. Sections are not under test here.
    pub fn press_with(&self, q: &Request) -> Outcome<Ch> {
        let net = self.net.without(&[slot(73)]);
        let (card, tag) = self.owner(Victim).cards[0];
        named(Device::new(&net, &self.owner(Victim).seeds[0]).review(&empty_protocol(&net), &card, tag, None, q, None))?;
        let mut c = self.clone();
        if q.one_time.is_none() {
            c.approved.push((card.key, q.msg(&net)));
        }
        Ok(c)
    }
    pub fn press(&self, t: &Tx, lo: usize, hi: usize) -> Outcome<Ch> {
        self.press_with(&self.request(&t.groups, t, t, lo, hi, Victim, None))
    }

    /// A fork from tick 2 on which the thief has deposited 500, and that note.
    pub fn fork(&self) -> Outcome<(Ch, Nt)> {
        let d = self.early.as_ref().unwrap();
        let t = d.mk(2, &[ce(Thief, &[Out(Thief, 500, 8)])], &Opt { vbal: -502, id: 8, ..Opt::default() });
        let note = Nt { who: Thief, rcm: num(8), psi: t.b.pairs[0].1, v: 500 };
        Ok((d.add(&[t])?, note))
    }

    /// Lifts t to the anchor of tick `high`, along the path of the anchor of tick `low`.
    pub fn lift(&self, high: u64, low: u64, mut t: Tx) -> Tx {
        if let Some(l) = self.ar.lift(&self.net, self.at(low), self.at(high)) {
            t.vs.iter_mut().for_each(|v| v.0.insert(0, Lift { low: t.anchor, ..l.clone() }));
            (t.len, t.anchor) = (self.at(high), self.anchor(high));
        }
        t
    }
}

/// The victim has notes 0 to 2 and the thief notes 3 and 4, of 100 each, made at tick 1. The chain stands at tick 3.
pub fn world(net: &Net) -> Outcome<(Ch, Vec<Nt>)> {
    let owners = Rc::new([1, 2, 3].map(|s| Owner::single(net, num(s))));
    let mut ar = Archive::new(net);
    ar.keep = u64::MAX / 2;
    let c = Ch { net: net.clone(), ar, tick: 0, owners, approved: vec![], ids: vec![], counter: 0, early: None }.to(1);
    let who = [Victim, Victim, Victim, Thief, Thief];
    let outs: Vec<Act> = who.iter().zip(0..).map(|(w, i)| Out(*w, 100, i)).collect();
    let groups: Vec<Ce> = outs.chunks(net.p.c).map(|l| ce(Thief, l)).collect();
    let t = c.mk(1, &groups, &Opt { vbal: -502, id: 7, ..Opt::default() });
    let notes = who.iter().zip(0..).map(|(w, i)| Nt { who: *w, rcm: num(i), psi: net.input(I_PSI, t.b.pairs[i as usize].1), v: 100 }).collect();
    let early = c.add(&[t])?;
    let mut c = early.to(3);
    c.early = Some(Rc::new(early));
    Ok((c, notes))
}
