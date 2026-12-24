//! Bytes of bodies, stamps, blocks and statements, and the header's words (sections 8 and 17; `WireForms.lean`).

use crate::bundle::{Body, Head, Mint};
use crate::chain::{Block, Pack};
use crate::net::{tag, Net, C};
use crate::{bytes, num, word, W, Z};

fn le(out: &mut Vec<u8>, x: u64, n: usize) {
    out.extend(&x.to_le_bytes()[..n]);
}
pub fn body(b: &Body) -> Vec<u8> {
    let (h, mut o) = (&b.head, vec![]);
    le(&mut o, h.n, 2);
    o.push((h.till != 0) as u8 + 2 * (h.coin != Z) as u8 + 4 * (h.lane != Z) as u8);
    le(&mut o, h.vbal as u64, 8);
    le(&mut o, h.branch, 4);
    le(&mut o, h.till, if h.till != 0 { 4 } else { 0 });
    o.extend(bytes(&[h.coin, h.lane].into_iter().filter(|w| *w != Z).collect::<Vec<_>>()));
    o.extend(bytes(&h.cells));
    le(&mut o, h.memo.len() as u64, 2);
    o.extend(bytes(&h.memo));
    le(&mut o, b.x, 3);
    o.extend(b.pairs.iter().flat_map(|p| bytes(&[p.0, p.1])));
    le(&mut o, b.fee, 8);
    o.extend(bytes(&[b.cm_chg]));
    o
}
/// The flag for one anchor, and its chain length.
fn anchor_field(p: &Pack) -> Vec<u8> {
    [&[1], &p.anchor.to_le_bytes()[..4]].concat()
}
pub fn pack(p: &Pack) -> Vec<u8> {
    let mut o = vec![];
    le(&mut o, p.bodies.len() as u64, 4);
    o.extend(p.bodies.iter().flat_map(body));
    o.extend(anchor_field(p));
    le(&mut o, p.evidence.len() as u64, 4);
    o.extend(&p.evidence);
    o
}
pub fn block(b: &Block) -> Vec<u8> {
    let mut o = vec![];
    le(&mut o, b.packs.len() as u64, 2);
    o.extend(b.packs.iter().flat_map(pack));
    le(&mut o, b.mints.len() as u64, 4);
    for m in &b.mints {
        o.extend(bytes(&[m.id, m.kappa]));
        le(&mut o, m.v, 8);
    }
    o
}
/// The length of `block(b)`.
pub fn block_len(b: &Block) -> usize {
    let optional = |h: &Head| 4 * (h.till != 0) as usize + 32 * ((h.coin != Z) as usize + (h.lane != Z) as usize);
    let body = |y: &Body| 60 + optional(&y.head) + 32 * (y.head.cells.len() + y.head.memo.len()) + 64 * y.pairs.len();
    6 + 72 * b.mints.len()
        + b.packs.iter().map(|p| 13 + p.evidence.len() + p.bodies.iter().map(body).sum::<usize>()).sum::<usize>()
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n)?;
        self.0 = b;
        Some(a)
    }
    fn le(&mut self, n: usize) -> Option<u64> {
        Some(word(self.take(n)?)[0])
    }
    fn word(&mut self) -> Option<W> {
        Some(word(self.take(32)?))
    }
    fn list<T>(&mut self, n: u64, f: impl Fn(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        (0..n).map(|_| f(self)).collect()
    }
    /// A word that is present exactly when it is not 0.
    fn optional(&mut self, present: bool, n: usize) -> Option<W> {
        if present {
            Some(word(self.take(n)?)).filter(|w| *w != Z)
        } else {
            Some(Z)
        }
    }
    fn body(&mut self) -> Option<Body> {
        let (n, flags) = (self.le(2)?, self.le(1).filter(|f| *f < 8)?);
        let (vbal, branch) = (self.le(8)? as i64, self.le(4)?);
        let till = self.optional(flags & 1 > 0, 4)?[0];
        let (coin, lane) = (self.optional(flags & 2 > 0, 32)?, self.optional(flags & 4 > 0, 32)?);
        let cells = self.list(n.div_ceil(C as u64), Self::word)?;
        let len = self.le(2)?;
        let head = Head { n, cells, vbal, branch, till, coin, lane, memo: self.list(len, Self::word)? };
        let (x, pairs) = (self.le(3)?, self.list(n, |r| Some((r.word()?, r.word()?)))?);
        Some(Body { head, x, pairs, fee: self.le(8)?, cm_chg: self.word()? })
    }
    fn pack(&mut self) -> Option<Pack> {
        let n = self.le(4).filter(|n| *n > 0)?;
        let bodies = self.list(n, Self::body)?;
        self.le(1).filter(|f| *f == 1)?; // rule [one]: a stamp names one anchor
        let (anchor, len) = (self.le(4)?, self.le(4)?);
        Some(Pack { bodies, anchor, evidence: self.take(len as usize)?.to_vec() })
    }
}
pub fn parse_block(x: &[u8]) -> Option<Block> {
    let mut r = Reader(x);
    let n = r.le(2)?;
    let packs = r.list(n, Reader::pack)?;
    let n = r.le(4)?;
    let mints = r.list(n, |r| Some(Mint { id: r.word()?, kappa: r.word()?, v: r.le(8)? }))?;
    r.0.is_empty().then_some(Block { packs, mints })
}

pub fn stamp_digest(net: &Net, p: &Pack) -> W {
    let y = [anchor_field(p), p.evidence.clone()].concat();
    let head = [num(p.bodies.len() as u64), num(y.len() as u64)];
    net.h(tag::STAMP, &head.into_iter().chain(y.chunks(32).map(word)).collect::<Vec<_>>())
}
/// The root of the block's tree in the header, beside the new anchor.
pub fn block_root(net: &Net, b: &Block) -> W {
    let mut l: Vec<W> = b.packs.iter().flat_map(|p| &p.bodies).map(|y| y.wtxid(net, &Z)).collect();
    let (ids, leaves) =
        (l.len(), b.packs.iter().flat_map(|p| &p.bodies).map(|y| y.pairs.len() + 1).sum::<usize>() + b.mints.len());
    l.extend(b.packs.iter().map(|p| stamp_digest(net, p)).chain(b.mints.iter().map(|m| m.cm(net))));
    net.h2(tag::HEAD, &[ids as u64, (l.len() - ids) as u64, leaves as u64, 0], &net.tree(tag::BLOCK, &l))
}
/// The statement that `RootCheck.parse` reads: the anchor, then for each bundle a count and its words.
pub fn statement(anchor: &W, bundles: &[Vec<W>]) -> Vec<u8> {
    let mut o = bytes(&[*anchor]);
    for b in bundles {
        le(&mut o, b.len() as u64, 4);
        o.extend(bytes(b));
    }
    o
}
