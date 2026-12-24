//! Notes, plans, bodies and the statements V and S (sections 2 to 10).

use crate::keys::{Account, Address};
use crate::net::{tag, Net, C, MAX, T_MAX};
use crate::{num, num2, Path, Rng, W, Z};

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Note {
    pub pk: W,
    pub v: u64,
    pub psi: W,
    pub rcm: W,
}
impl Note {
    pub fn kappa(&self, net: &Net) -> W {
        net.h2(tag::K, &self.rcm, &self.pk)
    }
    pub fn cm(&self, net: &Net) -> W {
        cm(net, &self.kappa(net), &self.psi, self.v)
    }
    /// The key of the note's nullifiers.
    pub fn ka(&self, net: &Net, a: &Address) -> W {
        net.ka(&net.h(tag::MK, &[a.nk, a.ak, self.rcm, self.psi]))
    }
}
pub fn cm(net: &Net, kappa: &W, psi: &W, v: u64) -> W {
    net.h(tag::CM, &[*kappa, *psi, num(v)])
}

/// A note that the transparent pool creates in the clear.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Mint {
    pub id: W,
    pub kappa: W,
    pub v: u64,
}
impl Mint {
    pub fn psi(net: &Net, id: &W) -> W {
        net.h(tag::MINT, &[*id])
    }
    pub fn cm(&self, net: &Net) -> W {
        cm(net, &self.kappa, &Self::psi(net, &self.id), self.v)
    }
}

/// The effecting data, which the signature covers.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Head {
    pub n: u64,
    pub cells: Vec<W>,
    pub vbal: i64,
    pub branch: u64,
    pub till: u64,
    pub coin: W,
    pub lane: W,
    pub memo: Vec<W>,
}
impl Head {
    pub fn txid(&self, net: &Net) -> W {
        let chunks: Vec<W> = self.memo.chunks(8).map(|c| net.h(tag::CHUNK, c)).collect();
        let sizes = num2(self.cells.len() as u64, self.memo.len() as u64);
        let first = [self.n, self.vbal as u64, self.branch, self.till];
        net.h(tag::TXID, &[first, sizes, self.coin, self.lane, net.tree(tag::MEMO, &chunks), net.tree(tag::CELLS, &self.cells)])
    }
    pub fn u(&self, net: &Net) -> W {
        if self.coin == Z {
            Z
        } else {
            net.h(tag::LANE, &[self.coin])
        }
    }
    fn prev(&self, k: usize) -> W {
        self.cells[(k + self.cells.len() - 1) % self.cells.len()]
    }
}

/// The effecting data and the proving data.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Body {
    pub head: Head,
    pub x: u64,
    pub pairs: Vec<(W, W)>,
    pub fee: u64,
    pub cm_chg: W,
}
/// The public inputs of V, without the anchor.
#[derive(Clone)]
pub struct VPub {
    pub first: bool,
    pub last: bool,
    pub has_u: bool,
    pub prev: W,
    pub cell: W,
    pub u: W,
    pub g: [(bool, W, W); C],
    pub vbal: u64,
    pub fee: u64,
    pub cm_chg: W,
    pub x: u64,
}
impl VPub {
    pub fn digest(&self, net: &Net) -> W {
        let flags = [self.first, self.last, self.has_u].into_iter().chain(self.g.iter().map(|g| g.0));
        let flags = flags.enumerate().map(|(i, b)| (b as u64) << i).sum();
        let mut w = vec![[flags, 0, self.vbal, self.fee], self.prev, self.cell, self.u, self.cm_chg, num(self.x)];
        w.extend(self.g.iter().flat_map(|g| [g.1, g.2]));
        net.h(tag::DV, &w)
    }
}
impl Body {
    pub fn vpub(&self, net: &Net, k: usize) -> VPub {
        let (h, first, last) = (&self.head, k == 0, k + 1 == self.head.cells.len());
        VPub {
            first,
            last,
            has_u: h.coin != Z,
            prev: h.prev(k),
            cell: h.cells[k],
            u: h.u(net),
            g: std::array::from_fn(|i| self.pairs.get(k * C + i).map_or((false, Z, Z), |p| (true, p.0, p.1))),
            vbal: if first { h.vbal as u64 } else { 0 },
            fee: if last { self.fee } else { 0 },
            cm_chg: if last { self.cm_chg } else { Z },
            x: self.x,
        }
    }
    /// D_0, f_0, D_1, f_1, ...
    pub fn words(&self, net: &Net) -> Vec<W> {
        let (h, m) = (&self.head, self.head.txid(net));
        let f = |k: usize| net.h(tag::DS, &[h.cells[k], m, num(k as u64), h.prev(k)]);
        (0..h.cells.len()).flat_map(|k| [self.vpub(net, k).digest(net), f(k)]).collect()
    }
    /// The leaves that the body adds to the note tree.
    pub fn leaves(&self) -> impl Iterator<Item = W> + '_ {
        self.pairs.iter().map(|p| p.0).chain([self.cm_chg])
    }
    pub fn wtxid(&self, net: &Net, stamp: &W) -> W {
        let groups: Vec<W> = (0..self.head.cells.len())
            .map(|k| net.h(tag::PAIRS, &self.pairs.iter().skip(C * k).take(C).flat_map(|p| [p.0, p.1]).collect::<Vec<_>>()))
            .collect();
        net.h(tag::WTXID, &[num2(self.x, self.fee), self.cm_chg, *stamp, self.head.txid(net), net.tree(tag::PROVING, &groups)])
    }
}

/// One position of a group.
#[derive(Clone)]
pub enum Act {
    Spend {
        note: Note,
        addr: Address,
        ground: bool,
    },
    /// s is the secret in the pad.
    Output {
        note: Note,
        s: W,
    },
    Unused,
}
#[derive(Clone)]
pub struct Pos {
    pub act: Act,
    pub beta: W,
    pub ak: W,
    pub theta: W,
}
/// The opening of a descriptor.
#[derive(Clone, Copy, Default)]
pub struct Link {
    pub rk: W,
    pub acts: W,
    pub rho: W,
    pub sum: u64,
    pub e_max: u64,
    pub owed: bool,
}
impl Link {
    pub fn rest(&self, net: &Net) -> W {
        net.h(tag::LINK, &[self.acts, self.rho, [self.sum, self.owed as u64, self.e_max, 0]])
    }
    pub fn cell(&self, net: &Net) -> W {
        net.h2(tag::CELL, &self.rk, &self.rest(net))
    }
}
#[derive(Clone)]
pub struct Group {
    pub pos: Vec<Pos>,
    pub zeta: W,
    pub gamma: W,
    pub link: Link,
}
/// The fee note: w is set aside, at most cap goes as fee, and the rest returns to pk.
#[derive(Clone, Copy)]
pub struct FeeNote {
    pub pk: W,
    pub rcm: W,
    pub w: u64,
    pub cap: u64,
}
impl FeeNote {
    fn kappa(&self, net: &Net) -> W {
        net.h2(tag::K, &self.rcm, &self.pk)
    }
}

/// A request to pay. The outputs are a payment key, a value and a seed for rcm.
#[derive(Clone, Default)]
pub struct Request {
    pub spends: Vec<(Note, Address)>,
    pub outputs: Vec<(W, u64, W)>,
    pub vbal: i64,
    pub cap: u64,
    pub change: W,
    pub till: u64,
    pub coin: W,
    pub lane: W,
    pub memo: Vec<W>,
    /// Fill the last group with outputs of value 0 to `change`.
    pub fill: bool,
}
/// A payment laid out for approval.
#[derive(Clone)]
pub struct Plan {
    pub head: Head,
    pub groups: Vec<Group>,
    pub fee: FeeNote,
    pub avk: W,
    pub tau: W,
    pub ground: W,
    pub by_u: bool,
}

fn rk(net: &Net, gamma: &W, pos: &[Pos]) -> W {
    net.h(tag::RK, &[*gamma].into_iter().chain(pos.iter().map(|p| p.ak)).collect::<Vec<_>>())
}
fn acts(net: &Net, pos: &[Pos], fee: Option<&FeeNote>) -> W {
    let alpha = |p: &Pos| match &p.act {
        Act::Spend { note, .. } => net.h2(tag::SPEND, &p.theta, &note.cm(net)),
        Act::Output { note, .. } => net.h2(tag::OUTPUT, &p.theta, &note.cm(net)),
        Act::Unused => Z,
    };
    let fee = fee.map_or(Z, |f| net.h2(tag::FEE, &f.kappa(net), &num2(f.w, f.cap)));
    net.h(tag::ACTS, &pos.iter().map(alpha).chain([fee]).collect::<Vec<_>>())
}
fn net_value(pos: &[Pos]) -> i128 {
    let v = |p: &Pos| match &p.act {
        Act::Spend { note, .. } => note.v as i128,
        Act::Output { note, .. } => -(note.v as i128),
        Act::Unused => 0,
    };
    pos.iter().map(v).sum()
}

impl Plan {
    /// The fee note takes what the inputs leave over. None if that is below the cap, or if nothing can serve as ground.
    /// The random words depend on hk and `fresh` only, not on the request as in section 14, so `fresh` must never repeat.
    pub fn new(net: &Net, acct: &Account, rq: &Request, fresh: W) -> Option<Plan> {
        let mut rng = Rng::keyed(net.h2(tag::CK, &acct.hk(net), &fresh));
        let by_u = rq.spends.is_empty();
        let ground = match rq.spends.first() {
            Some(s) => s.0.cm(net),
            None if rq.coin != Z => net.h(tag::LANE, &[rq.coin]),
            None => return None,
        };
        let tau = rng.word();
        let rho = net.h2(tag::RHO, &tau, &ground);
        let mut outputs = rq.outputs.clone();
        while rq.fill && (rq.spends.len() + outputs.len()) % C != 0 {
            outputs.push((rq.change, 0, rng.word()));
        }
        let mut list: Vec<Act> =
            rq.spends.iter().enumerate().map(|(i, s)| Act::Spend { note: s.0, addr: s.1, ground: i == 0 }).collect();
        for (pk, v, seed) in outputs {
            let s = rng.word();
            let psi = net.h2(tag::PAD, &rho, &s);
            list.push(Act::Output { note: Note { pk, v, psi, rcm: net.h2(tag::RCM, &seed, &psi) }, s });
        }
        let n = list.len();
        let c = n.div_ceil(C);
        list.resize(c * C, Act::Unused);
        let pos: Vec<Pos> = list
            .into_iter()
            .map(|act| {
                let beta = if let Act::Spend { addr, .. } = &act { addr.beta } else { rng.word() };
                Pos { act, beta, ak: net.h2(tag::OW, &acct.avk, &beta), theta: rng.word() }
            })
            .collect();
        let w = u64::try_from(net_value(&pos) - rq.vbal as i128).ok().filter(|w| rq.cap <= *w && *w <= MAX)?;
        let fee = FeeNote { pk: rq.change, rcm: rng.word(), w, cap: rq.cap };
        let mut sum = rng.word()[0].wrapping_sub(rq.vbal as u64);
        let mut groups = vec![];
        for (k, p) in pos.chunks(C).enumerate() {
            let last = k + 1 == c;
            sum = sum.wrapping_add(net_value(p) as u64).wrapping_sub(if last { w } else { 0 });
            let zeta = rng.word();
            let gamma = net.h2(tag::RANGE, &zeta, &num2(0, c as u64));
            let link =
                Link { rk: rk(net, &gamma, p), acts: acts(net, p, last.then_some(&fee)), rho, sum, e_max: u64::MAX, owed: false };
            groups.push(Group { pos: p.to_vec(), zeta, gamma, link });
        }
        let cells = groups.iter().map(|g| g.link.cell(net)).collect();
        let (vbal, till, coin, lane) = (rq.vbal, rq.till, rq.coin, rq.lane);
        let head = Head { n: n as u64, cells, vbal, branch: net.branch, till, coin, lane, memo: rq.memo.clone() };
        Some(Plan { head, groups, fee, avk: acct.avk, tau, ground, by_u })
    }
    /// For tests: recomputes the descriptors after a change to the actions, the fee note or the openings.
    pub fn rehash(&mut self, net: &Net) {
        let c = self.groups.len();
        for (k, g) in self.groups.iter_mut().enumerate() {
            (g.link.rk, g.link.acts) = (rk(net, &g.gamma, &g.pos), acts(net, &g.pos, (k + 1 == c).then_some(&self.fee)));
            self.head.cells[k] = g.link.cell(net);
        }
    }
    /// The checks of section 7 that concern the bundle itself.
    pub fn device_checks(&self, net: &Net, acct: &Account) -> Result<(), &'static str> {
        let c = self.groups.len();
        let need = |ok: bool, name| if ok { Ok(()) } else { Err(name) };
        need(self.head.branch == net.branch, "branch")?;
        need(c > 0 && self.groups.iter().all(|g| g.pos.len() == C), "dSome")?;
        need(self.head.cells.len() < 65536 && self.head.memo.len() < 65536, "dLen")?;
        need(self.head.cells.len() == c, "80")?;
        for (k, g) in self.groups.iter().enumerate() {
            let pos: Vec<Pos> = g.pos.iter().map(|p| Pos { ak: net.h2(tag::OW, &acct.avk, &p.beta), ..p.clone() }).collect();
            let gamma = net.h2(tag::RANGE, &g.zeta, &num2(0, c as u64));
            let link = Link { rk: rk(net, &gamma, &pos), acts: acts(net, &pos, (k + 1 == c).then_some(&self.fee)), ..g.link };
            need(link.cell(net) == self.head.cells[k], "dCell")?;
        }
        need(self.head.till != 0 || self.groups.iter().any(|g| g.link.e_max != u64::MAX), "77")?;
        need(acct.policy.t <= T_MAX, "78")?;
        let value: i128 = self.groups.iter().map(|g| net_value(&g.pos)).sum();
        need(value - self.fee.w as i128 == self.head.vbal as i128, "dNet")?;
        let shown = self.groups.iter().flat_map(|g| &g.pos).filter(|p| !matches!(p.act, Act::Unused)).count();
        need(self.head.n as usize <= shown, "75")?;
        need(self.head.n as usize == C * c, "86")
    }
    /// The version of the payment at an epoch and a fee.
    pub fn body(&self, net: &Net, x: u64, fee: u64) -> Body {
        let pair = |p: &Pos| match &p.act {
            Act::Spend { note, addr, .. } => Some((net.fin(&note.ka(net, addr), x), net.fin(&note.ka(net, addr), x + 1))),
            Act::Output { note, .. } => Some((note.cm(net), note.psi)),
            Act::Unused => None,
        };
        let pairs = self.groups.iter().flat_map(|g| &g.pos).filter_map(pair).collect();
        Body { head: self.head.clone(), x, pairs, fee, cm_chg: self.change(fee).cm(net) }
    }
    /// The change of the fee note.
    pub fn change(&self, fee: u64) -> Note {
        Note { pk: self.fee.pk, v: self.fee.w.wrapping_sub(fee), psi: *self.head.cells.last().unwrap(), rcm: self.fee.rcm }
    }
    pub fn outputs(&self) -> impl Iterator<Item = Note> + '_ {
        self.groups
            .iter()
            .flat_map(|g| &g.pos)
            .filter_map(|p| if let Act::Output { note, .. } = p.act { Some(note) } else { None })
    }
    pub fn kappa_chg(&self, net: &Net) -> W {
        self.fee.kappa(net)
    }
}

/// The epoch in which a note was created, read from its path.
pub fn birth(net: &Net, path: &Path) -> u64 {
    path[net.d_i + net.lg_e..].iter().enumerate().map(|(i, s)| (s.0 as u64) << i).sum()
}
