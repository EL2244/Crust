//! Notes, descriptors, the statements V and S, lifts and items (Sections 1 to 6, 10 and 15).
use crate::checks::*;
use crate::history::{History, Keyed, Row};
use crate::lockstep;
use crate::net::{tag, Net};
use crate::word::*;

impl Net {
    pub fn ak(&self, avk: W, beta: W) -> W {
        self.h(tag::AK, &[avk, beta])
    }
    pub fn kappa(&self, rcm: W, pk: W) -> W {
        self.h(tag::OWN, &[rcm, pk])
    }
    pub fn cm(&self, kappa: W, psi: W, v: u64) -> W {
        self.h(tag::CM, &[kappa, psi, num(v)])
    }
    pub fn mk(&self, nk: W, ak: W, rcm: W, psi: W) -> W {
        self.h(tag::MK, &[self.input(I_MK_NK, nk), ak, rcm, self.input(I_MK_PSI, psi)])
    }
    pub fn nf(&self, mk: W, e: u64) -> W {
        self.h(tag::NF, &[mk, ZERO, num(self.input_n(I_NF_J, e))])
    }
    pub fn alpha(&self, spend: bool, theta: W, cm: W) -> W {
        let t = if spend || self.off(I_A_KIND) { tag::SPEND } else { tag::OUTPUT };
        self.h(t, &[theta, self.input(I_A, cm)])
    }
    pub fn alpha_fee(&self, kappa: W, w: u64, cap: u64) -> W {
        self.h(tag::FEE, &[self.input(I_F_K, kappa), num2(self.input_n(I_F_W, w), self.input_n(I_F_CAP, cap))])
    }
    pub fn rk(&self, gamma: W, aks: impl Iterator<Item = W>) -> W {
        let xs: Vec<W> = std::iter::once(gamma).chain(aks.map(|a| self.input(I_RK_O, a))).collect();
        self.h(tag::RK, &xs)
    }
    pub fn gamma(&self, zeta: W, lo: u64, hi: u64) -> W {
        self.h(tag::RANGE, &[zeta, self.input(I_AL_RNG, num2(lo, hi))])
    }
    pub fn anchor(&self, e: u64, rt: W, hist: W, span: W) -> W {
        self.h(tag::ANCHOR, &[num(self.input_n(I_AN_E, e)), rt, hist, span])
    }
    pub fn msg(&self, txid: W, lo: u64, hi: u64) -> W {
        self.h(tag::MSG, &[txid, self.input(I_MSG_RNG, num2(lo, hi))])
    }
    pub fn cm_change(&self, kappa: W, last: W, v: u64) -> W {
        self.cm(kappa, self.input(I_CMF_A, last), v)
    }
    /// The row of a position that is not virtual.
    pub fn blank_row(&self) -> Row {
        if self.p.lock_age == 0 { Row::default() } else { lockstep::blank() }
    }
    pub fn item(&self, digest: W, anchor: W) -> W {
        self.h(tag::ITEM, &[digest, anchor])
    }
}

/// The opening of a descriptor.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Opening {
    pub rk: W,
    pub acts: W,
    pub rho: W,
    pub sigma: u64,
    pub e_max: u64,
    pub owed: bool,
}

impl Opening {
    pub fn rest(&self, net: &Net) -> W {
        let tail = [net.input_n(I_L_S, self.sigma), net.input_n(I_L_OWED, self.owed as u64), net.input_n(I_L_X, self.e_max), 0];
        net.h(tag::LINK, &[self.acts, net.input(I_L_RHO, self.rho), tail])
    }
    pub fn descriptor(&self, net: &Net) -> W {
        net.h(tag::CELL, &[self.rk, self.rest(net)])
    }
}

/// A position. The three words are (nk, psi, rcm) for a spend; an output uses the first two for (s, kappa).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Position {
    pub spend: bool,
    pub by_cm: bool,
    pub virt: bool,
    pub v: u64,
    pub ak: W,
    pub x: W,
    pub theta: W,
    pub f: W,
    pub t: W,
    pub path: Path,
    /// The row of a virtual action, which is empty while the slot is.
    pub row: Row,
}

impl Position {
    fn is_virtual(&self, net: &Net) -> bool {
        net.p.lock_age != 0 && self.virt
    }
    /// pk of a spend, pad of an output.
    fn y(&self, net: &Net, rho: W) -> W {
        if self.spend {
            net.h(tag::PK, &[net.input(I_PK_O, self.ak), net.h(tag::NK, &[self.x])])
        } else {
            net.h(tag::PAD, &[net.input(I_PAD_RHO, rho), self.x])
        }
    }
    pub fn cm(&self, net: &Net, rho: W) -> W {
        let y = self.y(net, rho);
        if self.spend { net.cm(net.kappa(self.t, y), self.f, self.v) } else { net.cm(self.f, net.input(I_PSI, y), self.v) }
    }
    pub fn birth(&self, net: &Net) -> u64 {
        bits(self.path.iter().skip(net.p.d_i + net.p.lg_e as usize).map(|s| s.0))
    }
    pub fn mk(&self, net: &Net) -> W {
        net.mk(self.x, self.ak, self.t, self.f)
    }
    pub fn keyed(&self, net: &Net, on: bool) -> Keyed {
        if self.is_virtual(net) {
            let k = lockstep::key(net, self.ak, &self.row);
            return (on && (self.spend || k.0), k.1, k.2);
        }
        (on && self.spend, self.mk(net), self.birth(net))
    }
    fn alpha(&self, net: &Net, rho: W) -> W {
        if self.is_virtual(net) { lockstep::alpha(net, self.ak, &self.row) } else { net.alpha(self.spend, self.theta, self.cm(net, rho)) }
    }
    /// The leaf that the position must find in the note tree.
    fn leaf(&self, net: &Net, rho: W, e: u64) -> Option<W> {
        if self.is_virtual(net) { lockstep::leaf(net, self.ak, e, &self.row) } else { self.spend.then(|| self.cm(net, rho)) }
    }
    pub fn pair(&self, net: &Net, rho: W, e: u64) -> (W, W) {
        let (keyed, mk, _) = self.keyed(net, true);
        if keyed {
            (net.nf(mk, e), net.nf(mk, e.wrapping_add(1)))
        } else if self.is_virtual(net) {
            lockstep::pair(net, self.ak, e, &self.row)
        } else {
            (self.cm(net, rho), self.y(net, rho))
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VPub {
    pub anchor: W,
    pub first: bool,
    pub last: bool,
    pub has_u: bool,
    pub prev: W,
    pub a: W,
    pub u: W,
    /// (on, tg0, tg1) for each position.
    pub pairs: Vec<(bool, W, W)>,
    pub vbal: u64,
    pub fee: u64,
    pub cm_chg: W,
    pub e: u64,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VWit {
    pub e: u64,
    pub rt: W,
    pub hist: W,
    pub span: W,
    pub gamma: W,
    pub rho: W,
    pub tau: W,
    pub ground: W,
    pub new: bool,
    pub by_u: bool,
    pub e_max: u64,
    pub pos: Vec<Position>,
    pub prev: Opening,
    pub kappa_chg: W,
    pub w: u64,
    pub feemax: u64,
    pub history: History,
}

impl VPub {
    /// X(k).
    pub fn words(&self, k: u64) -> Vec<W> {
        let flags = bits([self.first, self.last, self.has_u].into_iter().chain(self.pairs.iter().map(|g| g.0)));
        let mut x = vec![[flags, k, self.vbal, self.fee], self.prev, self.a, self.u, self.cm_chg, num(self.e)];
        x.extend(self.pairs.iter().flat_map(|g| [g.1, g.2]));
        x
    }
    /// H_V(X(0)).
    pub fn digest(&self, net: &Net) -> W {
        net.h(tag::V, &self.words(0))
    }
    pub fn item(&self, net: &Net) -> W {
        net.item(self.digest(net), self.anchor)
    }
    /// The item of one proof for both statements.
    pub fn joint_item(&self, net: &Net, txid: W, j: u64) -> W {
        net.item(net.h(tag::VS, &[&[txid][..], &self.words(j)].concat()), self.anchor)
    }
}

impl VWit {
    fn clear(&self, x: &VPub) -> bool {
        self.by_u || x.pairs.iter().zip(&self.pos).any(|(g, p)| g.0 && p.spend && p.by_cm)
    }

    /// The opening of this group's descriptor.
    pub fn opening(&self, net: &Net, x: &VPub) -> Opening {
        let mut alphas = vec![];
        let mut sigma = self.prev.sigma.wrapping_sub(x.vbal);
        for (g, p) in x.pairs.iter().zip(&self.pos) {
            alphas.push(if g.0 { p.alpha(net, self.rho) } else { ZERO });
            if g.0 {
                sigma = if p.spend { sigma.wrapping_add(p.v) } else { sigma.wrapping_sub(p.v) };
            }
        }
        alphas.push(if x.last { net.alpha_fee(self.kappa_chg, self.w, self.feemax) } else { ZERO });
        Opening {
            rk: net.rk(self.gamma, self.pos.iter().map(|p| p.ak)),
            acts: net.h(tag::ACTS, &alphas),
            rho: self.rho,
            sigma: sigma.wrapping_sub(if x.last { self.w } else { 0 }),
            e_max: self.e_max,
            owed: (self.new || self.prev.owed) && !self.clear(x),
        }
    }

    fn shape_ok(&self, net: &Net) -> bool {
        self.pos.len() == net.p.c
            && self.pos.iter().all(|p| p.path.len() == net.p.d_i + net.p.d_h && p.row.shape() == net.blank_row().shape())
            && self.history.shape_ok(net)
    }
}

/// V without the reads: what the circuit of V checks beside the history proof's verifier.
pub fn check_v_outer(net: &Net, x: &VPub, w: &VWit) -> Verdict {
    if x.pairs.len() != net.p.c || !w.shape_ok(net) {
        return Err(SHAPE);
    }
    net.need(ANC, x.anchor == net.anchor(w.e, w.rt, w.hist, w.span))?;
    net.need(XE, x.e == w.e)?;
    net.need(LINK, x.prev == w.prev.descriptor(net))?;
    net.need(CELL, x.a == w.opening(net, x).descriptor(net))?;
    net.need(NEW1, !x.first || w.new)?;
    net.need(NEW_OK, !w.new || !w.prev.owed)?;
    net.need(KEEP, w.new || w.rho == w.prev.rho)?;
    net.need(RHO, !w.clear(x) || w.rho == net.h(tag::RHO, &[w.tau, w.ground]))?;
    net.need(CLR_U, !w.by_u || w.ground == x.u)?;
    net.need(HAS_U, !w.by_u || x.has_u)?;
    net.need(X1, w.e <= w.e_max)?;
    net.need(WMAX, w.w <= net.p.max)?;
    net.need(CAPW, w.feemax <= w.w)?;
    net.need(FEE, x.fee <= w.feemax)?;
    net.need(CM_F, !x.last || x.cm_chg == net.cm_change(w.kappa_chg, x.a, w.w.wrapping_sub(x.fee)))?;
    for (g, p) in x.pairs.iter().zip(&w.pos) {
        net.need(RNG, p.v <= net.p.max)?;
        if g.0 {
            let pair = p.pair(net, w.rho, w.e);
            net.need(G0, g.1 == pair.0)?;
            net.need(G1, g.2 == pair.1)?;
            net.need(PATH, p.leaf(net, w.rho, w.e).is_none_or(|leaf| net.climb(tag::NODE, leaf, &p.path) == w.rt))?;
            net.need(CLR, !(p.spend && p.by_cm) || w.ground == p.cm(net, w.rho))?;
        }
        if p.is_virtual(net) {
            net.need(KIND, !p.spend)?;
            net.need(VZERO, p.v == 0)?;
            if g.0 {
                lockstep::check(net, p.ak, w.e, &p.row)?;
            }
        }
    }
    let keyed: Vec<Keyed> = x.pairs.iter().zip(&w.pos).map(|(g, p)| p.keyed(net, g.0)).collect();
    w.history.outer(net, w.e, &keyed)
}

pub fn check_v(net: &Net, x: &VPub, w: &VWit) -> Verdict {
    check_v_outer(net, x, w)?;
    w.history.inner(net, &w.hist)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SPub {
    pub a: W,
    pub j: u64,
    pub txid: W,
    pub prev: W,
}

impl SPub {
    pub fn item(&self, net: &Net) -> W {
        net.h(tag::S, &[self.a, self.txid, num(self.j), self.prev])
    }
}

/// `auth` holds the head row (root, hv; t) and r rows (key, uw; path).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SWit {
    pub avk: W,
    pub gamma: W,
    pub rest: W,
    pub betas: Vec<W>,
    pub lo: u64,
    pub hi: u64,
    pub auth: Vec<Row>,
}

pub const ALG: u64 = 1;

pub fn policy(net: &Net, t: u64, root: W, hv: W) -> W {
    net.h(tag::POLICY, &[[t, ALG, net.p.d as u64, 0], root, hv])
}

/// The checks (57) to (60) on the rows of a quorum.
pub fn check_quorum(net: &Net, avk: W, rows: &[Row]) -> Verdict {
    let (head, rows) = rows.split_first().ok_or(SHAPE)?;
    let (t, root) = (head.ns[0], head.ws[0]);
    net.need(slot(57), avk == policy(net, t, root, head.ws[1]))?;
    let mut seat = 0;
    for (k, r) in rows.iter().enumerate() {
        net.need(slot(58), net.climb(tag::MEMBER, net.h(tag::KEYLEAF, &r.ws), &r.path) == root)?;
        let place = bits(r.path.iter().map(|s| s.0));
        net.need(slot(59), k == 0 || k as u64 >= t || seat < place)?;
        seat = place;
    }
    net.need(slot(60), t <= rows.len() as u64)
}

/// S without its signatures. Returns the pairs (key, message) that must be signed.
pub fn check_s(net: &Net, x: &SPub, w: &SWit) -> Verdict<Vec<(W, W)>> {
    let shape = w.betas.len() == net.p.c
        && w.auth.len() == net.p.r + 1
        && w.auth[0].shape() == if net.p.spread { (5 + net.p.c, 3, 0, 0) } else { (2, 1, 0, 0) }
        && w.auth[1..].iter().all(|r| r.shape() == (2, 0, 0, net.p.d));
    if !shape {
        return Err(SHAPE);
    }
    let rk = net.rk(w.gamma, w.betas.iter().map(|b| net.ak(w.avk, *b)));
    net.need(S_OPEN, x.a == net.h(tag::CELL, &[rk, w.rest]))?;
    net.need(S_LO, w.lo <= x.j)?;
    net.need(S_HI, x.j < w.hi)?;
    if net.p.spread { crate::spread::check(net, x, w)? } else { check_quorum(net, w.avk, &w.auth)? }
    let msg = net.msg(x.txid, w.lo, w.hi);
    Ok(if net.off(S_SIG) { vec![] } else { w.auth[1..].iter().map(|r| (r.ws[0], msg)).collect() })
}

/// The anchor `low` lies under the anchor that opens to (e, rt, hist, span).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lift {
    pub low: W,
    pub e: u64,
    pub rt: W,
    pub hist: W,
    pub span: W,
    pub path: Path,
}

/// Down a chain of lifts, to the anchor at which V was proved.
pub fn unlift(net: &Net, mut anchor: W, lifts: &[Lift]) -> Verdict<W> {
    for l in lifts {
        if l.path.len() != net.p.lg_e as usize + 2 {
            return Err(SHAPE);
        }
        net.need(LIFT_AN, anchor == net.anchor(l.e, l.rt, l.hist, l.span))?;
        net.need(LIFT_IN, net.climb(tag::SPAN, l.low, &l.path) == l.span)?;
        anchor = l.low;
    }
    Ok(anchor)
}
