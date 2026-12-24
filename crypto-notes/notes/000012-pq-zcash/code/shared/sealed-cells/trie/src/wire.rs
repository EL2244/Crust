//! The byte form of a witness: one frame for the top, if any, and one for each part.
use crate::*;
use base::need;

/// A string of bits and a list of 32-byte values.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Frame {
    pub bits: Vec<bool>,
    pub values: Vec<Dg>,
}

impl Frame {
    /// An inner node on a path.
    pub fn inner(&mut self) {
        self.bits.push(true);
    }
    /// The end of a path: an empty node, or a leaf with its key.
    pub fn end(&mut self, k: Option<&Dg>) {
        self.bits.extend([false, k.is_some()]);
        self.values.extend(k);
    }
    /// A hash beside a path or at a cut.
    pub fn hash(&mut self, h: &Dg) {
        self.bits.push(*h != Z);
        if *h != Z {
            self.values.push(*h);
        }
    }
    /// number of bits (4) || bits, least first, zero padded || values
    pub fn encode(&self) -> Vec<u8> {
        let mut o = (self.bits.len() as u32).to_le_bytes().to_vec();
        o.extend(self.bits.chunks(8).map(|c| c.iter().rev().fold(0u8, |a, b| a << 1 | *b as u8)));
        o.extend(base::bytes(self.values.as_flattened()));
        o
    }
}

/// Reads a frame in place.
#[derive(Clone)]
pub(crate) struct Reader<'a> {
    bits: &'a [u8],
    len: usize,
    at: usize,
    values: &'a [u8],
}

impl<'a> Reader<'a> {
    /// Refuses unread a frame of more than `most` bits.
    pub fn new(b: &'a [u8], most: usize) -> Option<Reader<'a>> {
        let len = u32::from_le_bytes(b.get(..4)?.try_into().ok()?) as usize;
        if len > most {
            return None;
        }
        let n = len.div_ceil(8);
        let (bits, values) = (b.get(4..4 + n)?, &b[4 + n..]);
        need("trie.frame.pad", len % 8 == 0 || bits[n - 1] >> (len % 8) == 0).then_some(Reader { bits, len, at: 0, values })
    }
    pub fn bit(&mut self) -> Option<bool> {
        self.at += 1;
        (self.at <= self.len).then(|| self.bits[(self.at - 1) / 8] >> ((self.at - 1) % 8) & 1 == 1)
    }
    pub fn value(&mut self) -> Option<Dg> {
        let (v, rest) = self.values.split_at_checked(32)?;
        self.values = rest;
        Some(std::array::from_fn(|i| u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap())))
    }
    pub fn hash(&mut self) -> Option<Dg> {
        if !self.bit()? {
            return Some(Z);
        }
        let h = self.value()?;
        (h != Z || need("trie.hash.nonzero", false)).then_some(h)
    }
    pub fn done(&self) -> bool {
        need("trie.frame.bits", self.at == self.len) && need("trie.frame.values", self.values.is_empty())
    }
}

/// The witness of a block, as encoded frames.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Witness {
    pub top: Option<Vec<u8>>,
    pub parts: Vec<Vec<u8>>,
}

impl Witness {
    pub fn len(&self) -> usize {
        self.top.iter().chain(&self.parts).map(|f| f.len()).sum()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Where the nodes of a witness come from.
pub(crate) trait Source: Sized {
    /// The two children of an inner node, or the content of a node that ends a path.
    fn open(self, keys: &[Dg], d: usize) -> Result<[Self; 2], Option<Dg>>;
    fn hash(&self) -> Dg;
}

/// Lays out the witness for sorted, distinct keys.
pub(crate) fn write<S: Source>(root: S, keys: &[Dg]) -> Witness {
    let mut w = Witness::default();
    if keys.is_empty() {
        return w;
    }
    let mut f = Frame::default();
    let top = keys.len() > PART;
    walk(root, keys, 0, &mut f, top.then_some(&mut w.parts));
    if top {
        w.top = Some(f.encode());
    } else {
        w.parts.push(f.encode());
    }
    w
}

fn walk<S: Source>(s: S, keys: &[Dg], d: usize, f: &mut Frame, mut parts: Option<&mut Vec<Vec<u8>>>) {
    match s.open(keys, d) {
        Err(end) => f.end(end.as_ref()),
        Ok(kids) => {
            f.inner();
            let (l, r) = split(keys, d);
            for (kid, ks) in kids.into_iter().zip([l, r]) {
                match parts.as_deref_mut() {
                    _ if ks.is_empty() => f.hash(&kid.hash()),
                    Some(p) if ks.len() <= PART => {
                        f.hash(&kid.hash());
                        let mut g = Frame::default();
                        walk(kid, ks, d + 1, &mut g, None);
                        p.push(g.encode());
                    }
                    p => walk(kid, ks, d + 1, f, p),
                }
            }
        }
    }
}
