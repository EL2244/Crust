//! Trees of facts outside the circuit: the roots that validators compute, the openings that a prover knows, and cuts.
use base::{keyed, kdom, need, Dg, Z};
use std::collections::HashMap;

/// A node of a tree of facts.
pub fn sn(l: &Dg, r: &Dg) -> Dg { keyed(&kdom("st"), &[*l, *r].concat()) }
/// The fact that wraps the root of an authority proof.
pub fn au(y: &Dg) -> Dg { keyed(&kdom("st"), &[&[5][..], y].concat()) }

/// A tree packed to the left, in which an odd value moves up a level. levels[0] holds the leaves.
#[derive(Clone, Default)]
pub struct Packed { levels: Vec<Vec<Dg>> }
impl Packed {
    pub fn new(leaves: Vec<Dg>) -> Packed {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let up = levels.last().unwrap().chunks(2).map(|p| if p.len() == 2 { sn(&p[0], &p[1]) } else { p[0] }).collect();
            levels.push(up);
        }
        Packed { levels }
    }
    pub fn leaves(&self) -> &[Dg] { &self.levels[0] }
    pub fn len(&self) -> usize { self.levels[0].len() }
    /// Z for no leaves.
    pub fn root(&self) -> Dg { self.levels.last().unwrap().first().copied().unwrap_or(Z) }
    /// The node over a piece of the tree.
    pub fn node(&self, p: Piece) -> Dg { let h = p.height(); self.levels[h][p.start >> h] }
    fn record(&self, k: &mut Known) {
        for w in self.levels.windows(2) { for (p, up) in w[0].chunks(2).zip(&w[1]) { if p.len() == 2 { k.0.insert(*up, (p[0], p[1])); } } }
    }
}

/// The leaves start..start + len of a packed tree, which lie under one node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Piece { pub start: usize, pub len: usize }
impl Piece {
    pub fn height(&self) -> usize { self.len.next_power_of_two().trailing_zeros() as usize }
    /// The two children of the node, for len >= 2.
    pub fn split(&self) -> (Piece, Piece) {
        let h = self.len.next_power_of_two() / 2;
        (Piece { start: self.start, len: h }, Piece { start: self.start + h, len: self.len - h })
    }
}

/// The root that a list of transactions asks for: the value lane holds the facts of the cells, the authority lane au of the authority roots.
#[derive(Clone)]
pub struct Target { pub lanes: [Packed; 2], /** the roots of the authority proofs, in the order of their lane */ pub authority: Vec<Dg> }
impl Target {
    pub fn new(values: Vec<Dg>, authority: Vec<Dg>) -> Target {
        Target { lanes: [Packed::new(values), Packed::new(authority.iter().map(au).collect())], authority }
    }
    /// Rule C3: transactions (key, facts of the cells, authority root) in increasing order of key.
    /// The key is the txid as bytes for a block's seal, and the height followed by the txid for a range seal.
    pub fn sorted<K: Ord>(mut txs: Vec<(K, Vec<Dg>, Dg)>) -> Target {
        txs.sort_by(|a, b| a.0.cmp(&b.0));
        Target::new(txs.iter().flat_map(|t| t.1.clone()).collect(), txs.iter().map(|t| t.2).collect())
    }
    pub fn root(&self) -> Dg { sn(&self.lanes[0].root(), &self.lanes[1].root()) }
}

/// Openings of nodes.
#[derive(Clone, Default)]
pub struct Known(pub HashMap<Dg, (Dg, Dg)>);
impl Known {
    pub fn join(&mut self, l: &Dg, r: &Dg) -> Dg { let x = sn(l, r); self.0.insert(x, (*l, *r)); x }
    pub fn open(&self, x: &Dg) -> Option<(Dg, Dg)> { self.0.get(x).copied() }
    pub fn learn(&mut self, t: &Target) { t.lanes.iter().for_each(|l| l.record(self)); self.join(&t.lanes[0].root(), &t.lanes[1].root()); }
    /// A circuit's tree: bits run level by level from the leaves, and a clear bit passes the left value up.
    pub fn tree(&mut self, values: &[Dg], bits: &[u64]) -> Dg {
        let (mut v, mut b) = (values.to_vec(), bits.iter());
        while v.len() > 1 { v = v.chunks(2).map(|p| if *b.next().unwrap() == 1 { self.join(&p[0], &p[1]) } else { p[0] }).collect(); }
        v[0]
    }
    /// Everything under u within the given depth: value -> (depth, parent), by a shortest climb.
    pub fn under(&self, u: &Dg, depth: usize) -> HashMap<Dg, (usize, Dg)> {
        let (mut seen, mut row) = (HashMap::from([(*u, (0, *u))]), vec![*u]);
        for d in 1..=depth {
            let mut next = vec![];
            for x in &row { if let Some((l, r)) = self.open(x) { for y in [l, r] { seen.entry(y).or_insert_with(|| { next.push(y); (d, *x) }); } } }
            row = next;
        }
        seen
    }
}

/// The bits of a tree over n positions (a power of two) that packs its first k values to the left.
pub fn packing(n: usize, k: usize) -> Vec<u64> { used_bits(&(0..n).map(|i| i < k).collect::<Vec<_>>()) }
/// The bits of a tree that joins two halves whenever the right one holds a used position.
pub fn used_bits(used: &[bool]) -> Vec<u64> {
    let (mut u, mut bits) = (used.to_vec(), vec![]);
    while u.len() > 1 { bits.extend(u.chunks(2).map(|p| p[1] as u64)); u = u.chunks(2).map(|p| p[0] || p[1]).collect(); }
    bits
}

/// A dropped part of a release: the node of a lane at the given height and index.
#[derive(Clone, PartialEq, Debug)]
pub struct Cut { pub lane: u8, pub height: u8, pub index: u16, pub digest: Dg }
/// What travels with a release beside its object: the lengths of its lanes and its cuts. The facts come from the bodies.
#[derive(Clone, PartialEq, Debug)]
pub struct Listing { pub len: [u16; 2], pub cuts: Vec<Cut> }
pub const LANE: usize = 1024;
impl Listing {
    pub fn whole(t: &Target) -> Listing { Listing { len: [0, 1].map(|l| t.lanes[l].len() as u16), cuts: vec![] } }
    /// Cut away every leaf that keep refuses, under as few nodes as possible. No proof changes.
    pub fn cut(t: &Target, keep: impl Fn(usize, usize) -> bool) -> Listing {
        fn go(t: &Packed, lane: usize, p: Piece, keep: &dyn Fn(usize, usize) -> bool, out: &mut Vec<Cut>) {
            if (p.start..p.start + p.len).all(|i| !keep(lane, i)) {
                out.push(Cut { lane: lane as u8, height: p.height() as u8, index: (p.start >> p.height()) as u16, digest: t.node(p) });
            } else if p.len > 1 { let (a, b) = p.split(); go(t, lane, a, keep, out); go(t, lane, b, keep, out); }
        }
        let mut l = Listing::whole(t);
        for lane in 0..2 { if l.len[lane] > 0 { go(&t.lanes[lane], lane, Piece { start: 0, len: l.len[lane] as usize }, &keep, &mut l.cuts); } }
        l
    }
    pub fn encode(&self) -> Vec<u8> {
        let mut b = [self.len[0].to_le_bytes(), self.len[1].to_le_bytes()].concat();
        for c in &self.cuts { b.extend([c.lane, c.height]); b.extend(c.index.to_le_bytes()); b.extend(base::bytes(&c.digest)); }
        b
    }
    pub fn decode(b: &[u8]) -> Option<Listing> {
        if b.len() < 4 || (b.len() - 4) % 36 != 0 { return None; }
        let h = |x: &[u8]| u16::from_le_bytes([x[0], x[1]]);
        let cuts = b[4..].chunks(36).map(|c| Cut { lane: c[0], height: c[1], index: h(&c[2..]), digest: base::words(&c[4..]).try_into().unwrap() }).collect();
        Some(Listing { len: [h(b), h(&b[2..])], cuts })
    }
    /// The root over the kept leaves of each lane, in order, and the cuts. The openings go into k.
    pub fn root(&self, kept: [&[Dg]; 2], k: &mut Known) -> Option<Dg> {
        fn go(p: Piece, cuts: &mut std::iter::Peekable<std::vec::IntoIter<&Cut>>, kept: &mut std::slice::Iter<Dg>, k: &mut Known) -> Option<Dg> {
            if let Some(c) = cuts.next_if(|c| c.height as usize == p.height() && (c.index as usize) << c.height == p.start) { return Some(c.digest); }
            if p.len == 1 { return kept.next().copied(); }
            let (a, b) = p.split(); let (l, r) = (go(a, cuts, kept, k)?, go(b, cuts, kept, k)?);
            Some(k.join(&l, &r))
        }
        if !need("release.lanes", (1..=LANE).contains(&(self.len[0] as usize)) && self.len[1] as usize <= LANE && self.cuts.iter().all(|c| c.lane < 2)) { return None; }
        let mut half = [Z; 2];
        for lane in 0..2 {
            let (mut cuts, mut kept) = (self.cuts.iter().filter(|c| c.lane as usize == lane).collect::<Vec<_>>().into_iter().peekable(), kept[lane].iter());
            if self.len[lane] > 0 { half[lane] = go(Piece { start: 0, len: self.len[lane] as usize }, &mut cuts, &mut kept, k)?; }
            if !need("release.used", cuts.next().is_none() && kept.next().is_none()) { return None; }
        }
        Some(k.join(&half[0], &half[1]))
    }
}
