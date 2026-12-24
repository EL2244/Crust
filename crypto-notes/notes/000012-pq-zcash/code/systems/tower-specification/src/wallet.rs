//! Keys, notes, and the wallet's plan, prove and accept (Sections 1, 2 and 14).
use crate::archive::Archive;
use crate::bundle::*;
use crate::checks::*;
use crate::device::{Action, FeeNote, Group, Request};
use crate::history::{History, Keyed, Row};
use crate::net::{tag, Net};
use crate::signer::Signature;
use crate::vars::Witnessed;
use crate::state::{Anchor, State};
use crate::statement::*;
use crate::word::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Note {
    pub pk: W,
    pub psi: W,
    pub rcm: W,
    pub v: u64,
}

impl Note {
    pub fn cm(&self, net: &Net) -> W {
        net.cm(net.kappa(self.rcm, self.pk), self.psi, self.v)
    }
}

pub fn key(net: &Net, parent: W, role: u64, j: u64) -> W {
    net.h(tag::KEY, &[parent, num(role), num(j)])
}

/// What a host holds of an account.
#[derive(Clone, Copy, Debug)]
pub struct Account {
    pub avk: W,
    pub vr: W,
}

/// What a host holds for one address.
#[derive(Clone, Copy, Debug)]
pub struct Address {
    pub avk: W,
    pub beta: W,
    pub nk: W,
}

impl Account {
    pub fn address(&self, net: &Net, j: u64) -> Address {
        Address { avk: self.avk, beta: key(net, self.vr, 1, j), nk: key(net, self.vr, 2, j) }
    }
    pub fn hk(&self, net: &Net) -> W {
        key(net, self.vr, 3, 0)
    }
}

impl Address {
    pub fn ak(&self, net: &Net) -> W {
        net.ak(self.avk, self.beta)
    }
    pub fn pk(&self, net: &Net) -> W {
        net.h(tag::PK, &[net.input(I_PK_O, self.ak(net)), net.h(tag::NK, &[self.nk])])
    }
    pub fn mk(&self, net: &Net, n: &Note) -> W {
        net.mk(self.nk, self.ak(net), n.rcm, n.psi)
    }
}

/// A payment as the user asks for it.
#[derive(Clone, Debug, Default)]
pub struct Payment {
    /// Address number and note.
    pub inputs: Vec<(u64, Note)>,
    /// pk, value, and the seed of rcm.
    pub outputs: Vec<(W, u64, W)>,
    pub vbal: i64,
    pub feemax: u64,
    pub change_pk: W,
    pub memo: Vec<W>,
    pub id: W,
    pub expiry: u64,
    pub transparent: W,
}

/// The host's part of an action: s of an output, the address of a spend, and whether the note is the ground.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HostPart {
    s: W,
    address: u64,
    ground: bool,
}

type Drafted = (Action, W, HostPart);

struct Draft {
    head: Head,
    /// In the order of the request; None where an output is folded into the change.
    actions: Vec<Option<Drafted>>,
    ck: W,
    pub(crate) tau: W,
    pub(crate) ground: W,
    rho: W,
    w: u64,
    e_max: u64,
}

#[derive(Clone, Debug)]
pub struct Plan {
    pub request: Request,
    /// The key that signs: avk, or the one-time key.
    pub avk: W,
    /// Seed of the one-time key.
    pub one_time_seed: W,
    pub(crate) tau: W,
    pub(crate) ground: W,
    pub(crate) host: Vec<Vec<HostPart>>,
    pub(crate) prev: Opening,
}

fn parameter_words(net: &Net) -> [W; 3] {
    let p = &net.p;
    let dims = p.c as u64 + 256 * p.lg_e as u64 + (p.d_i as u64) * 65536 + ((p.d_h as u64) << 24);
    [[p.branch, p.pid, p.window, p.max], [dims, p.margin, p.max_n, p.fold as u64], num2(p.lag, p.room)]
}

fn draft(net: &Net, account: &Account, unspent: &dyn Fn(W) -> bool, tip_epoch: u64, q: &Payment, fresh: W) -> Option<Draft> {
    let max = net.p.max as i128;
    let mut view = parameter_words(net).to_vec();
    view.extend([
        net.h(tag::VIEW, &[account.avk, q.transparent]), net.h(tag::CHUNK, &q.memo), q.change_pk, q.id,
        [q.vbal as u64, q.feemax, tip_epoch, q.expiry], num(q.inputs.len() as u64),
    ]);
    view.extend(q.inputs.iter().map(|y| y.1.cm(net)));
    view.extend(q.outputs.iter().flat_map(|y| [y.0, num(y.1), y.2]));
    let ck = net.h(tag::CK, &[account.hk(net), fresh, net.h(tag::VIEW, &view)]);
    let coin = |i: usize| net.h(tag::COIN, &[ck, num(i as u64)]);

    let total = q.inputs.iter().map(|y| y.1.v as i128).sum::<i128>() - q.vbal as i128;
    let only_change = q.inputs.is_empty() && q.outputs.iter().all(|y| y.0 == q.change_pk);
    let folds = |y: &(W, u64, W)| net.p.fold && total <= max && y.0 == q.change_pk && !only_change;
    let kept: Vec<_> = q.outputs.iter().filter(|y| !folds(y)).collect();
    let w = total - kept.iter().map(|y| y.1 as i128).sum::<i128>();
    let n = q.inputs.len() + kept.len();
    let cms: WordSet = q.inputs.iter().map(|y| y.1.cm(net)).collect();
    let fine = q.feemax as i128 + q.outputs.iter().map(|y| y.1 as i128).sum::<i128>() == total
        && w <= max
        && (q.vbal as i128).abs() <= max
        && 0 < n
        && (q.inputs.len() + q.outputs.len()) as u64 <= net.p.max_n
        && kept.iter().all(|y| y.1 <= net.p.max)
        && cms.len() == q.inputs.len()
        && q.inputs.iter().all(|y| unspent(account.address(net, y.0).mk(net, &y.1)))
        && q.expiry < 1 << 32
        && q.memo.len() <= 32768;
    if !fine {
        return None;
    }
    let head = Head {
        n: n as u64, descriptors: vec![], vbal: q.vbal as u64, branch: net.p.branch, expiry: q.expiry, id: q.id,
        transparent: q.transparent, memo: q.memo.clone(),
    };
    let ground = if q.id == ZERO { q.inputs.first()?.1.cm(net) } else { head.u(net) };
    let rho = net.h(tag::RHO, &[coin(0), ground]);
    let spend = |(i, y): (usize, &(u64, Note))| {
        let host = HostPart { s: ZERO, address: y.0, ground: q.id == ZERO && y.1.cm(net) == ground };
        Some((Action { spend: true, note: y.1, theta: coin(4 * i + 4) }, account.address(net, y.0).beta, host))
    };
    let output = |(i, y): (usize, &(W, u64, W))| {
        let s = coin(4 * i + 2);
        let psi = net.input(I_PSI, net.h(tag::PAD, &[net.input(I_PAD_RHO, rho), s]));
        let note = Note { pk: y.0, psi, rcm: net.h(tag::RCM, &[y.2, psi]), v: y.1 };
        let host = HostPart { s, address: 0, ground: false };
        (!folds(y)).then(|| (Action { spend: false, note, theta: coin(4 * i + 1) }, coin(4 * i + 3), host))
    };
    let actions = q.inputs.iter().enumerate().map(spend).chain(q.outputs.iter().enumerate().map(output)).collect();
    let e_max = if net.p.window == 0 || q.expiry != 0 { u64::MAX } else { tip_epoch + net.p.window };
    Some(Draft { head, actions, ck, tau: coin(0), ground, rho, w: w as u64, e_max })
}

/// Plan. `one_time` gives the account key of a one-time seed.
pub fn plan(net: &Net, account: &Account, unspent: &dyn Fn(W) -> bool, tip_epoch: u64, q: &Payment, fresh: W,
            one_time: &dyn Fn(W) -> W) -> Option<Plan> {
    // A uniform order; the inputs are then listed as on the wire, so that the ground is the first spend there.
    let first = draft(net, account, unspent, tip_epoch, q, fresh)?;
    let mut order: Vec<usize> = (0..first.actions.len()).collect();
    order.sort_by_cached_key(|i| {
        let c = net.h(tag::COIN, &[first.ck, first.ck, num(*i as u64)]);
        [c[3], c[2], c[1], c[0]]
    });
    let k = q.inputs.len();
    let spends: Vec<usize> = order.iter().copied().filter(|i| *i < k).collect();
    let wired = Payment { inputs: spends.iter().map(|i| q.inputs[*i]).collect(), ..q.clone() };
    let order: Vec<usize> = order.iter().map(|i| spends.iter().position(|j| j == i).unwrap_or(*i)).collect();
    let d = draft(net, account, unspent, tip_epoch, &wired, fresh)?;

    let seed: Vec<W> = std::iter::once(d.ck).chain(order.iter().map(|i| num(*i as u64))).collect();
    let seed = net.h(tag::VIEW, &seed);
    let coin = |i: usize| net.h(tag::COIN, &[d.ck, seed, num(i as u64)]);
    let placed: Vec<Drafted> = order.iter().filter_map(|i| d.actions[*i]).collect();
    let chunks: Vec<&[Drafted]> = placed.chunks(net.p.c).collect();
    let (mut sigma, mut owed) = (coin(1)[0].wrapping_sub(d.head.vbal), d.head.id == ZERO);
    let mut groups = vec![];
    for (j, l) in chunks.iter().enumerate() {
        let fee = (j + 1 == chunks.len()).then(|| FeeNote { pk: q.change_pk, rcm: coin(0), w: d.w, feemax: q.feemax });
        for a in l.iter() {
            sigma = if a.0.spend { sigma.wrapping_add(a.0.note.v) } else { sigma.wrapping_sub(a.0.note.v) };
        }
        sigma = sigma.wrapping_sub(fee.map_or(0, |f| f.w));
        owed &= !l.iter().any(|a| a.2.ground);
        let betas = l.iter().map(|a| a.1).chain((0..net.p.c - l.len()).map(|i| coin(8 * i + 6))).collect();
        let actions = l.iter().map(|a| a.0).collect();
        groups.push(Group { actions, betas, zeta: coin(8 * j + 5), rho: d.rho, sigma, e_max: d.e_max, owed, fee });
    }
    let one_time_key = placed.iter().all(|a| !a.0.spend).then(|| one_time(coin(2)));
    let avk = one_time_key.unwrap_or(account.avk);
    let openings: Vec<Opening> = groups.iter().map(|g| g.opening(net, avk, 0, chunks.len() as u64)).collect();
    let head = Head { descriptors: openings.iter().map(|o| o.descriptor(net)).collect(), ..d.head };
    Some(Plan {
        request: Request { head, lo: 0, groups, one_time: one_time_key },
        avk,
        one_time_seed: coin(2),
        tau: d.tau,
        ground: d.ground,
        host: chunks.iter().map(|l| l.iter().map(|a| a.2).collect()).collect(),
        prev: *openings.last()?,
    })
}

/// A version of a payment with the witnesses of its groups.
#[derive(Clone, Debug)]
pub struct Version {
    pub body: Body,
    pub anchor: Anchor,
    pub witnesses: Vec<(VWit, SWit)>,
}

impl Version {
    pub fn witnessed(&self, net: &Net, signatures: &[Signature]) -> Vec<Witnessed> {
        let txid = self.body.head.txid(net);
        let group = |(j, w): (usize, &(VWit, SWit))| Witnessed {
            v: (self.body.v_pub(net, self.anchor.word, j), w.0.clone()),
            s: (self.body.head.s_pub(txid, j), w.1.clone()),
            signatures: signatures.chunks(net.p.r).nth(j).unwrap_or(signatures).to_vec(),
        };
        self.witnesses.iter().enumerate().map(group).collect()
    }
}

/// Where the prover gets its advice. A bad answer makes V false, and nothing is released.
pub trait Advice {
    fn path(&self, leaf: &W) -> Option<Path>;
    fn history(&self, ps: &[Keyed]) -> Option<History>;
    fn unspent(&self, mk: W) -> bool;
}

/// Advice from the whole chain, under the anchor of length n.
pub struct FromArchive<'a>(pub &'a Net, pub &'a Archive, pub u64);

impl Advice for FromArchive<'_> {
    fn path(&self, leaf: &W) -> Option<Path> {
        self.1.path(self.0, self.2, leaf)
    }
    fn history(&self, ps: &[Keyed]) -> Option<History> {
        self.1.history(self.0, self.2, ps)
    }
    fn unspent(&self, mk: W) -> bool {
        self.1.unspent(self.0, mk)
    }
}

impl Plan {
    /// The notes that the outputs make.
    pub fn outputs(&self) -> Vec<Note> {
        self.request.notes(false).collect()
    }

    /// The change note at this fee.
    pub fn change(&self, net: &Net, fee: u64) -> Option<Note> {
        self.request.change(net).map(|n| Note { v: n.v.saturating_sub(fee), ..n })
    }

    fn positions(&self, net: &Net, account: &Account, j: usize, advice: &dyn Advice) -> Option<Vec<Position>> {
        let g = &self.request.groups[j];
        let position = |(i, beta): (usize, &W)| {
            let blank = Position {
                spend: false, by_cm: false, virt: false, v: 0, ak: net.ak(self.avk, *beta), x: ZERO, theta: ZERO, f: ZERO,
                t: ZERO, path: vec![(false, ZERO); net.p.d_i + net.p.d_h], row: net.blank_row(),
            };
            let Some((a, host)) = g.actions.get(i).zip(self.host[j].get(i)) else { return Some(blank) };
            let used = Position { by_cm: host.ground, v: a.note.v, theta: a.theta, ..blank };
            Some(if a.spend {
                let nk = account.address(net, host.address).nk;
                Position { spend: true, x: nk, f: a.note.psi, t: a.note.rcm, path: advice.path(&a.note.cm(net))?, ..used }
            } else {
                Position { x: host.s, f: net.kappa(a.note.rcm, a.note.pk), ..used }
            })
        };
        g.betas.iter().enumerate().map(position).collect()
    }

    /// Prove, up to the proofs themselves: the body and the witnesses at this anchor and fee, released only if V is true.
    /// `auth` holds the rows of the quorum.
    pub fn version(&self, net: &Net, account: &Account, anchor: &Anchor, advice: &dyn Advice, auth: &[Row], fee: u64) -> Option<Version> {
        let v = self.untested(net, account, anchor, advice, auth, fee)?;
        let holds = |(j, w): (usize, &(VWit, SWit))| check_v(net, &v.body.v_pub(net, anchor.word, j), &w.0).is_ok();
        v.witnesses.iter().enumerate().all(holds).then_some(v)
    }

    /// The same without the test of V.
    pub fn untested(&self, net: &Net, account: &Account, anchor: &Anchor, advice: &dyn Advice, auth: &[Row], fee: u64) -> Option<Version> {
        let (q, e) = (&self.request, net.ep(anchor.len));
        let (lo, hi) = (q.lo as u64, q.hi() as u64);
        let mut prev = self.prev;
        let mut witnesses = vec![];
        for (j, g) in q.groups.iter().enumerate() {
            let pos = self.positions(net, account, j, advice)?;
            let keyed: Vec<Keyed> = pos.iter().map(|p| p.keyed(net, true)).collect();
            if keyed.iter().any(|k| k.0 && !advice.unspent(k.1)) {
                return None;
            }
            let fee_note = g.fee.unwrap_or(FeeNote { pk: ZERO, rcm: ZERO, w: 0, feemax: 0 });
            let by_u = j == 0 && q.head.id != ZERO && self.ground == q.head.u(net);
            let clears = by_u || self.host[j].iter().any(|h| h.ground);
            let (gamma, opening) = (net.gamma(g.zeta, lo, hi), g.opening(net, self.avk, lo, hi));
            let v = VWit {
                e, rt: anchor.rt, hist: anchor.hist, span: anchor.span, gamma, rho: g.rho,
                tau: if clears { self.tau } else { ZERO }, ground: if clears { self.ground } else { ZERO },
                new: j == 0, by_u, e_max: g.e_max, pos, prev, kappa_chg: net.kappa(fee_note.rcm, fee_note.pk),
                w: fee_note.w, feemax: fee_note.feemax, history: advice.history(&keyed)?,
            };
            let s = SWit { avk: self.avk, gamma, rest: opening.rest(net), betas: g.betas.clone(), lo, hi, auth: auth.to_vec() };
            witnesses.push((v, s));
            prev = opening;
        }
        let pairs = witnesses.iter().flat_map(|w| w.0.pos.iter().map(|p| p.pair(net, w.0.rho, e))).take(q.head.n as usize).collect();
        let body = Body { head: q.head.clone(), e, pairs, fee, cm_chg: self.change(net, fee).map_or(ZERO, |n| n.cm(net)) };
        Some(Version { body, anchor: *anchor, witnesses })
    }
}

/// Accept: credit a delivered note.
pub fn accept(net: &Net, chain: &Archive, k: &Address, n: &Note) -> Verdict {
    net.need(W_PK, n.pk == k.pk(net))?;
    net.need(W_LEAF, chain.block_of(&n.cm(net)).is_some())?;
    net.need(W_SPENT, chain.unspent(net, k.mk(net, n)))
}

/// Accept on a light host, from the tip's anchor and window, a path and history evidence for position 0.
pub fn accept_light(net: &Net, s: &State, k: &Address, n: &Note, path: &Path, evidence: &History) -> bool {
    let (tip, x, mk) = (s.tip(), net.ep(s.n), k.mk(net, n));
    let birth = bits(path.iter().skip(net.p.d_i + net.p.lg_e as usize).map(|p| p.0));
    let mut ps = vec![(false, ZERO, 0); net.p.c];
    ps[0] = (true, mk, birth);
    n.pk == k.pk(net)
        && path.len() == net.p.d_i + net.p.d_h
        && net.climb(tag::NODE, n.cm(net), path) == tip.rt
        && evidence.shape_ok(net)
        && evidence.outer(net, x, &ps).is_ok()
        && evidence.inner(net, &tip.hist).is_ok()
        && s.probe(net, x, &(net.nf(mk, x), net.nf(mk, x + 1))).is_ok()
}

impl Plan {
    /// Replaces each group's zeta, and with it the group words.
    pub fn rebind(&mut self, net: &Net, f: impl Fn(usize, W) -> W) {
        let (lo, hi) = (self.request.lo as u64, self.request.hi() as u64);
        for (j, g) in self.request.groups.iter_mut().enumerate() {
            g.zeta = f(j, g.zeta);
            self.prev = g.opening(net, self.avk, lo, hi);
            self.request.head.descriptors[j] = self.prev.descriptor(net);
        }
    }
}
