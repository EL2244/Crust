//! The device: requests, accounts, enrollment and the screen (Section 7), and quorums (Section 15).
use crate::bundle::Head;
use crate::checks::*;
use crate::history::Row;
use crate::keccak::cshake256;
use crate::net::{tag, Net};
use crate::pool::Section;
use crate::signer::{Key, Scheme, Signature};
use crate::statement::*;
use crate::tree;
use crate::wallet::{key, Account, Note};
use crate::word::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Action {
    pub spend: bool,
    pub note: Note,
    pub theta: W,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FeeNote {
    pub pk: W,
    pub rcm: W,
    pub w: u64,
    pub feemax: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Group {
    pub actions: Vec<Action>,
    pub betas: Vec<W>,
    pub zeta: W,
    pub rho: W,
    pub sigma: u64,
    pub e_max: u64,
    pub owed: bool,
    pub fee: Option<FeeNote>,
}

impl Group {
    pub fn opening(&self, net: &Net, avk: W, lo: u64, hi: u64) -> Opening {
        let mut alphas: Vec<W> = self.actions.iter().map(|a| net.alpha(a.spend, a.theta, a.note.cm(net))).collect();
        alphas.resize(alphas.len().max(net.p.c), ZERO);
        alphas.push(self.fee.map_or(ZERO, |f| net.alpha_fee(net.kappa(f.rcm, f.pk), f.w, f.feemax)));
        Opening {
            rk: net.rk(net.gamma(self.zeta, lo, hi), self.betas.iter().map(|b| net.ak(avk, *b))),
            acts: net.h(tag::ACTS, &alphas),
            rho: self.rho,
            sigma: self.sigma,
            e_max: self.e_max,
            owed: self.owed,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Request {
    pub head: Head,
    pub lo: usize,
    pub groups: Vec<Group>,
    /// avk', the host's one-time key.
    pub one_time: Option<W>,
}

impl Request {
    pub fn hi(&self) -> usize {
        self.lo + self.groups.len()
    }
    pub fn notes(&self, spend: bool) -> impl Iterator<Item = Note> + '_ {
        self.groups.iter().flat_map(|g| &g.actions).filter(move |a| a.spend == spend).map(|a| a.note)
    }
    fn fee(&self) -> Option<FeeNote> {
        self.groups.last()?.fee
    }
    /// The change at fee 0.
    pub fn change(&self, net: &Net) -> Option<Note> {
        let last = *self.head.descriptors.get(self.hi().saturating_sub(1)).unwrap_or(&ZERO);
        self.fee().map(|f| Note { pk: f.pk, psi: net.input(I_CMF_A, last), rcm: f.rcm, v: f.w })
    }
    pub fn msg(&self, net: &Net) -> W {
        net.msg(self.head.txid(net), self.lo as u64, self.hi() as u64)
    }
    pub fn net_value(&self) -> i128 {
        let sum = |spend| self.notes(spend).map(|n| n.v as i128).sum::<i128>();
        sum(true) - sum(false) - self.fee().map_or(0, |f| f.w as i128)
    }
    pub fn unshown(&self) -> u64 {
        let shown: usize = self.groups.iter().map(|g| g.actions.len()).sum();
        self.head.n.saturating_sub(shown as u64) + self.fee().is_none() as u64
    }

    pub fn check(&self, net: &Net, avk: W) -> Verdict {
        let (avk, vbal) = (self.one_time.unwrap_or(avk), self.head.vbal as i64 as i128);
        let opens = |(i, g): (usize, &Group)| {
            self.head.descriptors.get(self.lo + i) == Some(&g.opening(net, avk, self.lo as u64, self.hi() as u64).descriptor(net))
        };
        net.need(D_CELL, self.groups.iter().enumerate().all(opens))?;
        net.need(D_LEN, self.head.short())?;
        net.need(D_TMP, self.one_time.is_none() || self.notes(true).next().is_none())?;
        let within_vbal = self.net_value() <= vbal;
        let net_ok = if self.fee().is_some() { within_vbal } else { self.net_value() <= 0 };
        net.need(D_NET, net_ok && (self.head.id == ZERO || within_vbal))?;
        net.need(D_SOME, !self.groups.is_empty() && self.groups.iter().all(|g| g.betas.len() == net.p.c))
    }
}

/// t of up to 2^d keys, each with its upgrade word.
#[derive(Clone, Debug)]
pub struct Quorum {
    pub t: u64,
    pub members: Vec<(W, W)>,
    pub hv: W,
}

impl Quorum {
    pub fn leaves(&self, net: &Net) -> Vec<W> {
        self.members.iter().map(|k| net.h(tag::KEYLEAF, &[k.0, k.1])).collect()
    }
    pub fn root(&self, net: &Net) -> W {
        tree::root(net, tag::MEMBER, net.p.d, &self.leaves(net))
    }
    pub fn avk(&self, net: &Net) -> W {
        policy(net, self.t, self.root(net), self.hv)
    }
    /// The rows of S for the seats that signed, in rising order; the last one fills the remaining rows.
    pub fn rows(&self, net: &Net, seats: &[usize]) -> Vec<Row> {
        let leaves = self.leaves(net);
        let member = |k: usize| {
            let i = seats[k.min(seats.len() - 1)];
            let m = self.members.get(i).copied().unwrap_or((ZERO, ZERO));
            Row { ws: vec![m.0, m.1], path: tree::path(net, tag::MEMBER, net.p.d, &leaves, i), ..Row::default() }
        };
        let head = Row { ws: vec![self.root(net), self.hv], ns: vec![self.t], ..Row::default() };
        let rows = std::iter::once(head).chain((0..net.p.r.max(seats.len())).map(member)).collect();
        if net.p.spread { crate::spread::widen(net, rows) } else { rows }
    }
}

/// A member's signing key, and its pair (key, uw).
pub fn member(net: &Net, sk: W) -> (Key, (W, W)) {
    let k = Scheme::new(&net.chain_id).keygen(&key(net, sk, 5, ALG));
    let pair = (k.vk, net.h(tag::KW, &[sk]));
    (k, pair)
}

/// The host's one-time account for a range of outputs: one member and hv = 0.
pub fn one_time_account(net: &Net, seed: W) -> (Key, Quorum) {
    let (k, pair) = member(net, seed);
    (k, Quorum { t: 1, members: vec![pair], hv: ZERO })
}

#[derive(Clone, Debug)]
pub struct Roster {
    pub label: W,
    pub lz: W,
    pub t: u64,
    pub members: Vec<(W, W)>,
    pub shares: Vec<W>,
}

impl Roster {
    pub fn vr(&self, net: &Net) -> W {
        net.h(tag::VR, &[&[self.label, self.lz][..], &self.shares].concat())
    }
    pub fn quorum(&self, net: &Net) -> Quorum {
        Quorum { t: self.t, members: self.members.clone(), hv: net.h(tag::HV, &[self.vr(net)]) }
    }
}

/// The fields that a request carries for an account, beside its tag.
#[derive(Clone, Copy, Debug)]
pub struct Card {
    pub single: bool,
    pub label: W,
    pub t: u64,
    pub members: u64,
    pub seat: u64,
    pub root: W,
    /// 0 for a single account.
    pub vr: W,
    pub key: W,
    pub lz: W,
}

/// A line of the payment protocol.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Line {
    pub fingerprint: W,
    pub text: W,
    pub first: bool,
    pub kept: bool,
}

/// The payment protocol's check: given avk, vr and the request, it refuses or gives the lines.
pub type Protocol<'a> = &'a dyn Fn(W, W, &Request) -> Option<Vec<Line>>;

/// The empty protocol recovers nothing, so it keeps nothing.
pub fn empty_protocol(net: &Net) -> impl Fn(W, W, &Request) -> Option<Vec<Line>> + '_ {
    move |_, _, q| Some(q.notes(false).chain(q.change(net)).map(|n| Line { fingerprint: n.pk, text: ZERO, first: false, kept: false }).collect())
}

#[derive(Clone, Debug)]
pub struct Screen {
    pub avk: W,
    pub txid: W,
    pub range: (usize, usize, usize),
    pub head: Head,
    pub inputs: Vec<Note>,
    pub outputs: Vec<Note>,
    pub change: Option<Note>,
    pub net: i128,
    pub feemax: u64,
    pub lines: Vec<Line>,
    pub last_epoch: u64,
    pub unshown: u64,
    /// The section that was opened, and its surplus.
    pub section: Option<(Option<Section>, i128)>,
}

/// What leaves on approval: the signature on msg, and the transparent key's signature on txid.
pub struct Reply {
    pub signature: Option<Signature>,
    pub transparent: Option<Signature>,
}

/// A function of the seed, the parameters and the request.
pub struct Device<'a> {
    net: &'a Net,
    /// seed', the child of the seed that keys the accounts.
    seed: W,
    pool_seed: W,
}

impl<'a> Device<'a> {
    pub fn new(net: &'a Net, seed: &W) -> Self {
        let child = |name: &[u8]| cshake256(name, &to_bytes(seed));
        Device { net, seed: child(b"pq core"), pool_seed: child(b"pq transparent") }
    }

    /// seed', for comparisons with other implementations.
    pub fn account_seed(&self) -> W {
        self.seed
    }

    fn sub(&self, parent: W, role: u64, xs: &[W]) -> W {
        self.net.h(tag::ACCT, &[&[parent, num(role)][..], xs].concat())
    }

    /// The transparent key of single account i.
    pub fn transparent_key(&self, i: u64) -> Key {
        Scheme::new(&self.net.chain_id).keygen(&key(self.net, self.pool_seed, 0, i))
    }

    fn sk(&self, c: &Card) -> W {
        self.sub(self.seed, !c.single as u64, &[c.label])
    }

    /// The host's part of the account: avk and the view root.
    pub fn account(&self, c: &Card) -> Account {
        let vr = if c.single { key(self.net, self.sk(c), 4, 0) } else { c.vr };
        Account { avk: policy(self.net, c.t, c.root, self.net.h(tag::HV, &[vr])), vr }
    }

    fn tag(&self, c: &Card) -> W {
        let fields = [num(c.single as u64), self.account(c).avk, c.label, num(c.members), num(c.seat), c.key, c.lz];
        self.sub(self.sub(self.seed, 3, &[]), 3, &fields)
    }

    /// Enrolls single account i. Returns its card, tag and quorum.
    pub fn enroll_single(&self, i: u64) -> Verdict<(Card, W, Quorum)> {
        self.net.need(slot(67), i < 256)?;
        let sk = self.sub(self.seed, 0, &[num(i)]);
        let pair = member(self.net, sk).1;
        let quorum = Quorum { t: 1, members: vec![pair], hv: self.net.h(tag::HV, &[key(self.net, sk, 4, 0)]) };
        let lz = key(self.net, sk, 6, 0);
        let c = Card { single: true, label: num(i), t: 1, members: 1, seat: 0, root: quorum.root(self.net), vr: ZERO, key: pair.0, lz };
        Ok((c, self.tag(&c), quorum))
    }

    /// The pair (key, uw) under a label.
    pub fn export_pair(&self, label: W) -> (W, W) {
        member(self.net, self.sub(self.seed, 1, &[label])).1
    }

    pub fn export_share(&self, r: &Roster) -> W {
        let leaves = r.quorum(self.net).leaves(self.net);
        self.sub(self.seed, 2, &[&[r.label, r.lz, num(r.t)][..], &leaves].concat())
    }

    /// Enrolls a shared account. `opens_lz` is the transparent pool's test of lz.
    pub fn enroll_shared(&self, r: &Roster, opens_lz: bool) -> Verdict<(Card, W)> {
        let (net, n) = (self.net, r.members.len());
        net.need(slot(74), r.lz == ZERO || opens_lz)?;
        let sizes = 0 < r.t && (net.p.spread || r.t <= net.p.r as u64) && 2 <= n && r.t <= n as u64 && n <= 1 << net.p.d;
        net.need(slot(65), sizes && r.shares.len() == n)?;
        let distinct = r.members.iter().map(|k| k.1).collect::<WordSet>().len() == n;
        net.need(slot(66), r.members.windows(2).all(|p| lt(&p[0].0, &p[1].0)) && distinct)?;
        let own = self.export_pair(r.label);
        let seat = r.members.iter().position(|k| *k == own).unwrap_or(n);
        net.need(slot(68), r.shares.get(seat) == Some(&self.export_share(r)))?;
        let root = r.quorum(net).root(net);
        let c = Card { single: false, label: r.label, t: r.t, members: n as u64, seat: seat as u64, root, vr: r.vr(net), key: own.0, lz: r.lz };
        Ok((c, self.tag(&c)))
    }

    pub fn show_address(&self, c: &Card, tag: W, j: u64) -> Verdict<W> {
        self.net.need(slot(69), tag == self.tag(c))?;
        Ok(self.account(c).address(self.net, j).pk(self.net))
    }

    /// The checks on a request, and what the device shows. `transparent` names the single account whose key signs the section.
    pub fn review(&self, protocol: Protocol, c: &Card, tag: W, transparent: Option<u64>, q: &Request, section: Option<&Section>) -> Verdict<Screen> {
        let net = self.net;
        if q.head.branch != net.p.branch {
            return Err(BRANCH);
        }
        let opened = if !net.off(slot(73)) && (q.fee().is_some() || transparent.is_some()) {
            Some((section.cloned(), Section::surplus(net, &q.head, section).ok_or(slot(73))?))
        } else {
            None
        };
        net.need(slot(76), section.is_none_or(|s| s.digest(net) != ZERO))?;
        net.need(slot(69), tag == self.tag(c))?;
        let account = self.account(c);
        let lines = match protocol(account.avk, account.vr, q) {
            None if net.off(D_VIRT) => empty_protocol(net)(ZERO, ZERO, q).unwrap(),
            lines => lines.ok_or(D_VIRT)?,
        };
        net.need(slot(71), lines.len() == q.notes(false).count() + q.fee().is_some() as usize)?;
        q.check(net, account.avk)?;
        net.need(slot(75), c.single || q.unshown() == 0)?;
        let plain = q.head.id == ZERO && q.one_time.is_none();
        let own = net.off(slot(70)) || plain || (c.single && transparent.is_some_and(|i| num(i) == c.label));
        Ok(Screen {
            avk: account.avk,
            txid: q.head.txid(net),
            range: (q.lo, q.hi(), q.head.descriptors.len()),
            head: q.head.clone(),
            inputs: q.notes(true).collect(),
            outputs: q.notes(false).collect(),
            change: q.change(net),
            net: q.net_value(),
            feemax: q.fee().map_or(0, |f| f.feemax),
            lines: lines.into_iter().map(|l| Line { kept: own && l.kept, ..l }).collect(),
            last_epoch: q.groups.iter().map(|g| g.e_max.saturating_add(1)).min().unwrap_or(0),
            unshown: q.unshown(),
            section: opened,
        })
    }

    /// Reviews, asks the user, and signs.
    pub fn press(&self, protocol: Protocol, c: &Card, tag: W, transparent: Option<u64>, q: &Request, section: Option<&Section>,
                 approve: impl FnOnce(&Screen) -> bool) -> Verdict<Option<Reply>> {
        let screen = self.review(protocol, c, tag, transparent, q, section)?;
        if !approve(&screen) {
            return Ok(None);
        }
        let signature = if q.one_time.is_none() { member(self.net, self.sk(c)).0.sign(&q.msg(self.net)) } else { None };
        let read = screen.section.is_some() && section.is_some();
        let transparent = transparent.filter(|_| read).and_then(|i| self.transparent_key(i).sign(&screen.txid));
        Ok(Some(Reply { signature, transparent }))
    }
}
