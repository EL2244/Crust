//! The check that a pruned node runs on a block's nullifiers.
use crate::wire::Reader;
use crate::*;
use base::need;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The nullifiers are distinct and new, and the new root is right.
    Valid,
    /// The block breaks rule C0 or C4.
    Invalid,
    /// The bytes are not the witness, or some are missing. Nothing is known of the block.
    Junk,
}

enum Top {
    Inner,
    /// A subtree that no new key enters.
    Known(Dg),
    /// The end of some paths, with its leaf if it has one.
    End(Option<Dg>, std::ops::Range<usize>, usize),
    Cut,
}

struct Cut {
    old: Dg,
    depth: usize,
    keys: std::ops::Range<usize>,
}

/// A check in progress. It keeps whatever has passed, so a download can resume.
pub struct Check {
    keys: Vec<Dg>,
    old: Dg,
    top: Option<Vec<Top>>,
    cuts: Vec<Cut>,
    done: Vec<Dg>,
    repeated: bool,
    present: bool,
}

impl Check {
    /// `old` is nr(t - 1), and `nullifiers` are those of block t.
    pub fn new(old: &Dg, nullifiers: &[Dg]) -> Check {
        let mut keys = sorted(nullifiers);
        let repeated = !need("trie.repeat", keys.windows(2).all(|p| p[0] != p[1]));
        keys.dedup();
        let mut c = Check { keys, old: *old, top: None, cuts: vec![], done: vec![], repeated, present: false };
        if c.keys.is_empty() {
            c.top = Some(vec![Top::Known(*old)]);
        } else if c.keys.len() <= PART {
            c.top = Some(vec![Top::Cut]);
            c.cuts.push(Cut { old: *old, depth: 0, keys: 0..c.keys.len() });
        }
        c
    }
    pub fn needs_top(&self) -> bool {
        !self.repeated && self.top.is_none()
    }
    /// The first part that is still missing.
    pub fn missing(&self) -> Option<usize> {
        (!self.repeated && self.top.is_some() && self.done.len() < self.cuts.len()).then_some(self.done.len())
    }
    /// False if the bytes are wrong. New hashes are computed only once a piece has passed.
    pub fn top(&mut self, bytes: &[u8]) -> bool {
        let (mut top, mut cuts) = (vec![], vec![]);
        let Some(mut r) = Reader::new(bytes, TOP_BITS * self.keys.len()).filter(|_| self.needs_top()) else { return false };
        let h = read_top(&mut r, &self.keys, 0..self.keys.len(), 0, &mut top, &mut cuts);
        let ok = h.is_some_and(|h| r.done() && need("trie.top.root", h == self.old));
        if ok {
            for t in &mut top {
                if let Top::End(k, range, d) = t {
                    *t = Top::Known(refile(k.as_ref(), &self.keys[range.clone()], *d, &mut self.present));
                }
            }
            (self.top, self.cuts) = (Some(top), cuts);
        }
        ok
    }
    /// Takes the first missing part. False if the bytes are wrong.
    pub fn part(&mut self, bytes: &[u8]) -> bool {
        let (Some(i), Some(mut r)) = (self.missing(), Reader::new(bytes, PART_BITS)) else { return false };
        let (cut, mut again) = (&self.cuts[i], r.clone());
        let keys = &self.keys[cut.keys.clone()];
        let Some(old) = read_path(&mut r, keys, cut.depth, &mut |k, _, _| k.map_or(Z, leaf)) else { return false };
        let ok = r.done() && need("trie.part.hash", old == cut.old);
        if ok {
            let new = read_path(&mut again, keys, cut.depth, &mut |k, keys, d| refile(k, keys, d, &mut self.present));
            self.done.push(new.unwrap());
        }
        ok
    }
    /// The new root, once every piece has passed and no key is repeated or present.
    pub fn new_root(&self) -> Option<Dg> {
        if self.repeated || self.present || self.missing().is_some() {
            return None;
        }
        Some(rebuild(&mut self.top.as_ref()?.iter(), &mut self.done.iter()))
    }
    pub fn verdict(&self, new: &Dg) -> Verdict {
        if self.needs_top() || self.missing().is_some() {
            return Verdict::Junk;
        }
        match self.new_root() {
            Some(r) if need("trie.new.root", r == *new) => Verdict::Valid,
            _ => Verdict::Invalid,
        }
    }
}

/// The whole check on a whole witness.
pub fn check(old: &Dg, new: &Dg, nullifiers: &[Dg], w: &Witness) -> Verdict {
    let mut c = Check::new(old, nullifiers);
    if c.repeated {
        return Verdict::Invalid;
    }
    if c.needs_top() != w.top.is_some() || w.top.as_ref().is_some_and(|t| !c.top(t)) {
        return Verdict::Junk;
    }
    if !need("trie.parts", w.parts.len() <= c.cuts.len()) {
        return Verdict::Junk;
    }
    for p in &w.parts[..w.parts.len().min(c.cuts.len())] {
        if !c.part(p) {
            return Verdict::Junk;
        }
    }
    c.verdict(new)
}

fn rebuild<'a>(top: &mut impl Iterator<Item = &'a Top>, parts: &mut impl Iterator<Item = &'a Dg>) -> Dg {
    match top.next().unwrap() {
        Top::Known(h) => *h,
        Top::End(..) => unreachable!(),
        Top::Cut => *parts.next().unwrap(),
        Top::Inner => {
            let l = rebuild(top, parts);
            node(&l, &rebuild(top, parts))
        }
    }
}

/// The content of a node that ends the paths of `keys`.
fn read_end(r: &mut Reader, keys: &[Dg], d: usize) -> Option<Option<Dg>> {
    if !r.bit()? {
        return Some(None);
    }
    let k = r.value()?;
    (common(&k, &keys[0]) >= d || need("trie.leaf.path", false)).then_some(Some(k))
}

/// The new hash of such a node.
fn refile(k: Option<&Dg>, keys: &[Dg], d: usize, present: &mut bool) -> Dg {
    match k {
        Some(k) if keys.binary_search_by(|x| order(x, k)).is_ok() => *present |= !need("trie.present", false),
        Some(k) if common(k, &keys[0]) >= d => return with_leaf(keys, k, &leaf(k), d),
        _ => {}
    }
    root_at(keys, d)
}

/// R_d of `keys` and one more key `k`, whose leaf hash is known.
fn with_leaf(keys: &[Dg], k: &Dg, h: &Dg, d: usize) -> Dg {
    if keys.is_empty() {
        return *h;
    }
    let (l, r) = split(keys, d);
    if bit(k, d) {
        node(&root_at(l, d + 1), &with_leaf(r, k, h, d + 1))
    } else {
        node(&with_leaf(l, k, h, d + 1), &root_at(r, d + 1))
    }
}

/// The hash of a part, where `end` gives the hash of a node that ends a path.
fn read_path(r: &mut Reader, keys: &[Dg], d: usize, end: &mut impl FnMut(Option<&Dg>, &[Dg], usize) -> Dg) -> Option<Dg> {
    if !r.bit()? {
        return Some(end(read_end(r, keys, d)?.as_ref(), keys, d));
    }
    if d >= 256 {
        return None;
    }
    let (a, b) = split(keys, d);
    let mut side = |ks: &[Dg]| if ks.is_empty() { r.hash() } else { read_path(r, ks, d + 1, end) };
    Some(node(&side(a)?, &side(b)?))
}

fn read_top(
    r: &mut Reader,
    keys: &[Dg],
    range: std::ops::Range<usize>,
    d: usize,
    top: &mut Vec<Top>,
    cuts: &mut Vec<Cut>,
) -> Option<Dg> {
    if !r.bit()? {
        let k = read_end(r, &keys[range.clone()], d)?;
        top.push(Top::End(k, range, d));
        return Some(k.as_ref().map_or(Z, leaf));
    }
    if d >= 256 {
        return None;
    }
    top.push(Top::Inner);
    let mid = range.start + split(&keys[range.clone()], d).0.len();
    let mut h = [Z; 2];
    for (o, ks) in h.iter_mut().zip([range.start..mid, mid..range.end]) {
        *o = if ks.len() > PART {
            read_top(r, keys, ks, d + 1, top, cuts)?
        } else {
            let old = r.hash()?;
            if ks.is_empty() {
                top.push(Top::Known(old));
            } else {
                top.push(Top::Cut);
                cuts.push(Cut { old, depth: d + 1, keys: ks });
            }
            old
        };
    }
    Some(node(&h[0], &h[1]))
}
