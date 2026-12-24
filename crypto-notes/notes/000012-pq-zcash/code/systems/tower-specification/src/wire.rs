//! The wire format (Section 17). Encodings are canonical: parsing accepts exactly what printing gives.
use crate::bundle::*;
use crate::net::Net;
use crate::word::*;

fn put(out: &mut Vec<u8>, x: u64, bytes: usize) {
    out.extend(&x.to_le_bytes()[..bytes]);
}

fn put_words<'a>(out: &mut Vec<u8>, l: impl IntoIterator<Item = &'a W>) {
    l.into_iter().for_each(|w| out.extend(to_bytes(w)));
}

fn anchor_width(net: &Net) -> usize {
    net.p.d_h.div_ceil(8)
}

pub fn body(b: &Body) -> Vec<u8> {
    let (h, mut out) = (&b.head, vec![]);
    put(&mut out, h.n, 2);
    out.push((h.expiry != 0) as u8 + 2 * (h.id != ZERO) as u8 + 4 * (h.transparent != ZERO) as u8);
    put(&mut out, h.vbal, 8);
    put(&mut out, h.branch, 4);
    if h.expiry != 0 {
        put(&mut out, h.expiry, 4);
    }
    put_words(&mut out, [&h.id, &h.transparent].into_iter().filter(|w| **w != ZERO));
    put_words(&mut out, &h.descriptors);
    put(&mut out, h.memo.len() as u64, 2);
    put_words(&mut out, &h.memo);
    put(&mut out, b.e, 3);
    put_words(&mut out, b.pairs.iter().flat_map(|g| [&g.0, &g.1]));
    put(&mut out, b.fee, 8);
    put_words(&mut out, [&b.cm_chg]);
    out
}

/// The flag byte and the anchors of a stamp.
pub fn anchors(net: &Net, l: &[u64]) -> Vec<u8> {
    let same = l.iter().all(|a| *a == l[0]);
    let mut out = vec![same as u8];
    l.iter().take(if same { 1 } else { l.len() }).for_each(|a| put(&mut out, *a, anchor_width(net)));
    out
}

pub fn stamp(net: &Net, s: &Stamp) -> Vec<u8> {
    let mut out = vec![];
    put(&mut out, s.bodies.len() as u64, 4);
    s.bodies.iter().for_each(|b| out.extend(body(b)));
    out.extend(anchors(net, &s.anchors));
    put(&mut out, s.evidence.len() as u64, 4);
    out.extend(&s.evidence);
    out
}

pub fn block(net: &Net, b: &Block) -> Vec<u8> {
    let mut out = vec![];
    put(&mut out, b.stamps.len() as u64, 2);
    b.stamps.iter().for_each(|s| out.extend(stamp(net, s)));
    put(&mut out, b.mints.len() as u64, 4);
    for m in &b.mints {
        put_words(&mut out, [&m.id, &m.kappa]);
        put(&mut out, m.v, 8);
    }
    out
}

/// A reader that never allocates more than the input can fill.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n)?;
        self.0 = b;
        Some(a)
    }
    fn num(&mut self, n: usize) -> Option<u64> {
        Some(from_bytes(self.bytes(n)?)[0])
    }
    fn word(&mut self) -> Option<W> {
        Some(from_bytes(self.bytes(32)?))
    }
    fn words(&mut self, n: usize) -> Option<Vec<W>> {
        Some(self.bytes(n.checked_mul(32)?)?.chunks(32).map(from_bytes).collect())
    }
    /// A word that is present and nonzero, or absent.
    fn optional(&mut self, present: bool) -> Option<W> {
        if present { self.word().filter(|w| *w != ZERO) } else { Some(ZERO) }
    }
    fn list<T>(&mut self, width: usize, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.num(width)?;
        let mut l = vec![];
        for _ in 0..n {
            l.push(item(self)?);
        }
        Some(l)
    }

    fn body(&mut self, net: &Net) -> Option<Body> {
        let n = self.num(2)?;
        let flags = self.num(1).filter(|f| *f < 8)?;
        let (vbal, branch) = (self.num(8)?, self.num(4)?);
        let expiry = if flags & 1 == 1 { self.num(4).filter(|x| *x != 0)? } else { 0 };
        let (id, transparent) = (self.optional(flags & 2 == 2)?, self.optional(flags & 4 == 4)?);
        let descriptors = self.words(net.groups(n))?;
        let memo_len = self.num(2)? as usize;
        let memo = self.words(memo_len)?;
        let e = self.num(3)?;
        let pairs = self.words(2 * n as usize)?.chunks(2).map(|p| (p[0], p[1])).collect();
        let head = Head { n, descriptors, vbal, branch, expiry, id, transparent, memo };
        Some(Body { head, e, pairs, fee: self.num(8)?, cm_chg: self.word()? })
    }

    fn stamp(&mut self, net: &Net) -> Option<Stamp> {
        let bodies = self.list(4, |r| r.body(net)).filter(|l| !l.is_empty())?;
        let w = anchor_width(net);
        let anchors = match self.num(1)? {
            1 => vec![self.num(w)?; bodies.len()],
            0 => {
                let l = bodies.iter().map(|_| self.num(w)).collect::<Option<Vec<u64>>>()?;
                l.iter().any(|a| *a != l[0]).then_some(l)?
            }
            _ => return None,
        };
        let len = self.num(4)? as usize;
        Some(Stamp { bodies, anchors, evidence: self.bytes(len)?.to_vec() })
    }
}

fn whole<'a, T>(x: &'a [u8], f: impl FnOnce(&mut Reader<'a>) -> Option<T>) -> Option<T> {
    let mut r = Reader(x);
    f(&mut r).filter(|_| r.0.is_empty())
}

pub fn parse_body(net: &Net, x: &[u8]) -> Option<Body> {
    whole(x, |r| r.body(net))
}

pub fn parse_stamp(net: &Net, x: &[u8]) -> Option<Stamp> {
    whole(x, |r| r.stamp(net))
}

pub fn parse_block(net: &Net, x: &[u8]) -> Option<Block> {
    whole(x, |r| {
        let stamps = r.list(2, |r| r.stamp(net))?;
        let mints = r.list(4, |r| Some(Mint { id: r.word()?, kappa: r.word()?, v: r.num(8)? }))?;
        Some(Block { stamps, mints })
    })
}
