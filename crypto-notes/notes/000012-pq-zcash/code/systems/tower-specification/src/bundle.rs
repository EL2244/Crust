//! Bundles, identifiers, mints and stamps (Sections 5, 8 and 11).
use crate::checks::*;
use crate::net::{tag, Net};
use crate::statement::{SPub, VPub};
use crate::tree::tree;
use crate::word::*;

/// The effecting data.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Head {
    pub n: u64,
    pub descriptors: Vec<W>,
    /// Two's complement.
    pub vbal: u64,
    pub branch: u64,
    pub expiry: u64,
    pub id: W,
    pub transparent: W,
    pub memo: Vec<W>,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Body {
    pub head: Head,
    pub e: u64,
    pub pairs: Vec<(W, W)>,
    pub fee: u64,
    pub cm_chg: W,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mint {
    pub id: W,
    pub kappa: W,
    pub v: u64,
}

impl Mint {
    pub fn psi(net: &Net, id: W) -> W {
        net.h(tag::MINT, &[id])
    }
    pub fn cm(&self, net: &Net) -> W {
        net.cm(self.kappa, Mint::psi(net, self.id), self.v)
    }
}

impl Head {
    pub fn txid(&self, net: &Net) -> W {
        let chunks: Vec<W> = self.memo.chunks(8).map(|c| net.h(tag::CHUNK, c)).collect();
        let ctx = |x| net.input_n(I_M_CTX, x);
        net.h(tag::TXID, &[
            [net.input_n(I_M_N, self.n), net.input_n(I_M_VBAL, self.vbal), ctx(self.branch), ctx(self.expiry)],
            num2(self.descriptors.len() as u64, self.memo.len() as u64),
            net.input(I_M_CTX, self.id),
            net.input(I_M_LANE, self.transparent),
            net.input(I_M_MEMO, tree(net, tag::MEMO, &chunks)),
            tree(net, tag::CELLS, &self.descriptors),
        ])
    }

    pub fn short(&self) -> bool {
        self.descriptors.len() < 1 << 16 && self.memo.len() < 1 << 16
    }

    pub fn u(&self, net: &Net) -> W {
        if self.id == ZERO { ZERO } else { net.h(tag::LANE, &[self.id]) }
    }

    fn prev(&self, j: usize) -> W {
        let i = if j == 0 { self.descriptors.len() } else { j };
        *self.descriptors.get(i.saturating_sub(1)).unwrap_or(&ZERO)
    }

    pub fn s_pub(&self, txid: W, j: usize) -> SPub {
        SPub { a: *self.descriptors.get(j).unwrap_or(&ZERO), j: j as u64, txid, prev: self.prev(j) }
    }
}

impl Body {
    pub fn v_pub(&self, net: &Net, anchor: W, j: usize) -> VPub {
        let (h, c) = (&self.head, net.p.c);
        let last = j + 1 == h.descriptors.len();
        VPub {
            anchor,
            first: j == 0,
            last,
            has_u: h.id != ZERO,
            prev: h.prev(j),
            a: *h.descriptors.get(j).unwrap_or(&ZERO),
            u: h.u(net),
            pairs: (0..c).map(|i| self.pairs.get(j * c + i).map_or((false, ZERO, ZERO), |g| (true, g.0, g.1))).collect(),
            vbal: if j == 0 { h.vbal } else { 0 },
            fee: if last { self.fee } else { 0 },
            cm_chg: if last { self.cm_chg } else { ZERO },
            e: self.e,
        }
    }

    pub fn leaves(&self) -> impl Iterator<Item = W> + '_ {
        self.pairs.iter().map(|g| g.0).chain([self.cm_chg])
    }

    pub fn wtxid(&self, net: &Net, stamp: W) -> W {
        let c = net.p.c;
        let group = |j: usize| {
            let pairs = &self.pairs[(j * c).min(self.pairs.len())..((j + 1) * c).min(self.pairs.len())];
            net.h(tag::PAIRS, &pairs.iter().flat_map(|g| [g.0, g.1]).collect::<Vec<W>>())
        };
        let groups: Vec<W> = (0..self.head.descriptors.len()).map(group).collect();
        net.h(tag::WTXID, &[num2(self.e, self.fee), self.cm_chg, stamp, self.head.txid(net), tree(net, tag::PROVING, &groups)])
    }
}

/// Bodies with their anchors, given by chain length, and the evidence for their items.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Stamp {
    pub bodies: Vec<Body>,
    pub anchors: Vec<u64>,
    pub evidence: Vec<u8>,
}

/// The shielded part of a block.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Block {
    pub stamps: Vec<Stamp>,
    pub mints: Vec<Mint>,
}

impl Stamp {
    pub fn digest(&self, net: &Net) -> W {
        let mut y = crate::wire::anchors(net, &self.anchors);
        y.extend(&self.evidence);
        net.h(tag::STAMP, &[&[num(self.bodies.len() as u64)][..], &words_of(&y)].concat())
    }

    /// The digest that a version in the mempool takes when it has a transparent witness.
    pub fn digest_with_witness(&self, net: &Net, witness: &[u8]) -> W {
        let d = self.digest(net);
        if witness.is_empty() { d } else { net.h(tag::WITNESS, &[&[d][..], &words_of(witness)].concat()) }
    }

    /// Puts the bodies in the order of (1).
    pub fn sort(&mut self, net: &Net) {
        let mut l: Vec<_> = self.bodies.drain(..).zip(self.anchors.drain(..)).map(|y| (y.0.head.txid(net), y)).collect();
        l.sort_by(|a, b| cmp(&a.0, &b.0));
        (self.bodies, self.anchors) = l.into_iter().map(|y| y.1).unzip();
    }
}

impl Block {
    pub fn bodies(&self) -> impl Iterator<Item = (&Body, u64)> {
        self.stamps.iter().flat_map(|s| s.bodies.iter().zip(s.anchors.iter().copied()))
    }

    pub fn leaves(&self, net: &Net) -> Vec<W> {
        self.bodies().flat_map(|y| y.0.leaves()).chain(self.mints.iter().map(|m| m.cm(net))).collect()
    }

    /// (1): txid rises within each stamp, and the first txid from stamp to stamp.
    pub fn sorted(&self, net: &Net) -> bool {
        let rises = |l: &[W]| l.windows(2).all(|p| lt(&p[0], &p[1]));
        let ids: Vec<Vec<W>> = self.stamps.iter().map(|s| s.bodies.iter().map(|b| b.head.txid(net)).collect()).collect();
        let firsts: Vec<W> = ids.iter().filter_map(|l| l.first().copied()).collect();
        net.off(slot(1)) || (ids.iter().all(|l| rises(l)) && rises(&firsts))
    }

    pub fn sort(&mut self, net: &Net) {
        self.stamps.iter_mut().for_each(|s| s.sort(net));
        self.stamps.sort_by_cached_key(|s| s.bodies.first().map(|b| b.head.txid(net)).map(|t| [t[3], t[2], t[1], t[0]]));
    }

    /// The header's digest of the block's bodies, stamps and mints.
    pub fn digest(&self, net: &Net) -> W {
        let mut l: Vec<W> = self.bodies().map(|y| y.0.wtxid(net, ZERO)).collect();
        let bodies = l.len() as u64;
        l.extend(self.stamps.iter().map(|s| s.digest(net)).chain(self.mints.iter().map(|m| m.cm(net))));
        let leaves = self.bodies().map(|y| y.0.pairs.len() + 1).sum::<usize>() + self.mints.len();
        net.h(tag::HEAD, &[[bodies, l.len() as u64 - bodies, leaves as u64, 0], tree(net, tag::BLOCK, &l)])
    }
}
