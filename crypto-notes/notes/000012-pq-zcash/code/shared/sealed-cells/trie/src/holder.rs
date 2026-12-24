//! A holder's copy of the trie. The upper nodes are stored with their hashes. Below them the
//! keys lie in sorted pages, whose inner hashes are computed when needed.
use crate::wire::{write, Source};
use crate::*;
use std::collections::HashMap;

type Ref = u32;
const EMPTY: Ref = u32::MAX;
const PAGE: Ref = 1 << 31;

#[derive(Clone)]
struct Inner {
    hash: Dg,
    kids: [Ref; 2],
}

#[derive(Clone, Default)]
struct Page {
    hash: Dg,
    keys: Vec<Dg>,
    version: u64,
}

/// The hashes beside a pending key's path inside its page, valid while the page is unchanged.
#[derive(Clone)]
struct Pending {
    version: u64,
    depth: usize,
    siblings: Vec<Dg>,
}

#[derive(Clone)]
pub struct Holder {
    cap: usize,
    root: Ref,
    len: usize,
    inner: Vec<Inner>,
    pages: Vec<Page>,
    free_inner: Vec<Ref>,
    free_pages: Vec<Ref>,
    clock: u64,
    pending: HashMap<Dg, Pending>,
}

impl Default for Holder {
    fn default() -> Holder {
        Holder::new(64)
    }
}

impl Holder {
    /// An empty set, with at most `cap` keys to a page.
    pub fn new(cap: usize) -> Holder {
        assert!(cap >= 2);
        let (inner, pages, free_inner, free_pages, pending) = Default::default();
        Holder { cap, root: EMPTY, len: 0, inner, pages, free_inner, free_pages, clock: 0, pending }
    }
    /// Loads a list of keys. None if a key repeats.
    pub fn load(cap: usize, mut keys: Vec<Dg>) -> Option<Holder> {
        keys.sort_unstable_by(order);
        if keys.windows(2).any(|p| p[0] == p[1]) {
            return None;
        }
        let mut h = Holder::new(cap);
        h.len = keys.len();
        h.root = h.build(&keys, 0);
        Some(h)
    }
    /// Loads keys that arrive in 2^bits sorted batches, batch i holding those with the prefix i.
    pub fn load_batches(cap: usize, bits: usize, batch: &mut dyn FnMut(usize) -> Vec<Dg>) -> Holder {
        fn go(h: &mut Holder, d: usize, bits: usize, i: usize, batch: &mut dyn FnMut(usize) -> Vec<Dg>) -> Ref {
            if d == bits {
                let keys = batch(i);
                assert!(keys.len() > h.cap && keys.windows(2).all(|p| order(&p[0], &p[1]).is_lt()));
                h.len += keys.len();
                return h.build(&keys, d);
            }
            let kids = [go(h, d + 1, bits, 2 * i, batch), go(h, d + 1, bits, 2 * i + 1, batch)];
            h.new_inner(kids)
        }
        let mut h = Holder::new(cap);
        h.root = go(&mut h, 0, bits, 0, batch);
        h
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn root(&self) -> Dg {
        self.hash(self.root)
    }
    pub fn contains(&self, k: &Dg) -> bool {
        self.page_of(k).0.is_some_and(|p| p.keys.binary_search_by(|x| order(x, k)).is_ok())
    }
    /// All keys, in order.
    pub fn keys(&self) -> Vec<Dg> {
        let mut o = Vec::with_capacity(self.len);
        self.collect(self.root, &mut o);
        o
    }
    /// Bytes allocated for keys, pages and nodes, with 16 bytes of allocator overhead a page.
    pub fn bytes(&self) -> usize {
        let keys: usize = self.pages.iter().map(|p| 32 * p.keys.capacity() + 16).sum();
        keys + self.pages.len() * size_of::<Page>() + self.inner.len() * size_of::<Inner>()
    }
    /// Entry to the mempool. False if the key is filed. Otherwise the hashes inside its page
    /// are computed now, so that templates and the block itself need not.
    pub fn enter(&mut self, k: &Dg) -> bool {
        let (Some(page), depth) = self.page_of(k) else { return true };
        let (mut keys, mut siblings) = (&page.keys[..], vec![]);
        while keys.len() > 1 {
            let d = depth + siblings.len();
            let (l, r) = split(keys, d);
            let (own, other) = if bit(k, d) { (r, l) } else { (l, r) };
            siblings.push(root_at(other, d + 1));
            keys = own;
        }
        if keys.first() == Some(k) {
            return false;
        }
        let version = page.version;
        self.pending.insert(*k, Pending { version, depth, siblings });
        true
    }
    /// Leaving the mempool.
    pub fn forget(&mut self, k: &Dg) {
        self.pending.remove(k);
    }
    /// The witness of a block on the current root. Repeats are dropped, and filed keys are shown.
    pub fn witness(&self, nullifiers: &[Dg]) -> Witness {
        let mut keys = sorted(nullifiers);
        keys.dedup();
        write(Src::Node(self, self.root), &keys)
    }
    /// The root after filing these keys, for a template. None if one is repeated or filed.
    pub fn root_after(&mut self, nullifiers: &[Dg]) -> Option<Dg> {
        let keys = self.fresh(nullifiers)?;
        Some(self.file(self.root, &keys, 0, false).1)
    }
    /// Files a block's keys. False, and no change, if one is repeated or filed.
    pub fn apply(&mut self, nullifiers: &[Dg]) -> bool {
        let Some(keys) = self.fresh(nullifiers) else { return false };
        self.root = self.file(self.root, &keys, 0, true).0;
        self.len += keys.len();
        keys.iter().for_each(|k| self.forget(k));
        true
    }
    /// Undoes `apply`.
    pub fn undo(&mut self, nullifiers: &[Dg]) {
        let keys = sorted(nullifiers);
        self.root = self.remove(self.root, &keys, 0);
        self.len -= keys.len();
    }
    /// The witness of a block whose parent lies below the tip. `above` holds the nullifier
    /// lists of the blocks from that parent up to the tip.
    pub fn witness_below(&mut self, above: &[Vec<Dg>], nullifiers: &[Dg]) -> Witness {
        let all = above.concat();
        self.undo(&all);
        let w = self.witness(nullifiers);
        assert!(self.apply(&all));
        w
    }

    fn fresh(&self, nullifiers: &[Dg]) -> Option<Vec<Dg>> {
        let keys = sorted(nullifiers);
        (keys.windows(2).all(|p| p[0] != p[1]) && !keys.iter().any(|k| self.contains(k))).then_some(keys)
    }
    fn hash(&self, r: Ref) -> Dg {
        match r {
            EMPTY => Z,
            r if r >= PAGE => self.pages[(r - PAGE) as usize].hash,
            r => self.inner[r as usize].hash,
        }
    }
    fn page_of(&self, k: &Dg) -> (Option<&Page>, usize) {
        let (mut r, mut d) = (self.root, 0);
        while r < PAGE {
            r = self.inner[r as usize].kids[bit(k, d) as usize];
            d += 1;
        }
        ((r != EMPTY).then(|| &self.pages[(r - PAGE) as usize]), d)
    }
    fn collect(&self, r: Ref, o: &mut Vec<Dg>) {
        match r {
            EMPTY => {}
            r if r >= PAGE => o.extend(&self.pages[(r - PAGE) as usize].keys),
            r => self.inner[r as usize].kids.iter().for_each(|k| self.collect(*k, o)),
        }
    }
    fn new_inner(&mut self, kids: [Ref; 2]) -> Ref {
        let n = Inner { hash: node(&self.hash(kids[0]), &self.hash(kids[1])), kids };
        if let Some(r) = self.free_inner.pop() {
            self.inner[r as usize] = n;
            return r;
        }
        self.inner.push(n);
        self.inner.len() as Ref - 1
    }
    fn new_page(&mut self, keys: Vec<Dg>, hash: Dg) -> Ref {
        if keys.is_empty() {
            return EMPTY;
        }
        self.clock += 1;
        let p = Page { hash, keys, version: self.clock };
        if let Some(r) = self.free_pages.pop() {
            self.pages[(r - PAGE) as usize] = p;
            return r;
        }
        self.pages.push(p);
        PAGE + self.pages.len() as Ref - 1
    }
    fn take_page(&mut self, r: Ref) -> Vec<Dg> {
        if r == EMPTY {
            return vec![];
        }
        self.free_pages.push(r);
        std::mem::take(&mut self.pages[(r - PAGE) as usize]).keys
    }
    fn build(&mut self, keys: &[Dg], d: usize) -> Ref {
        if keys.len() <= self.cap {
            return self.new_page(keys.to_vec(), root_at(keys, d));
        }
        let (l, r) = split(keys, d);
        let kids = [self.build(l, d + 1), self.build(r, d + 1)];
        self.new_inner(kids)
    }
    /// The hash beside the path of `k` at depth `d`, if it is cached for this version of the page.
    fn cached(&self, k: &Dg, version: u64, d: usize) -> Option<Dg> {
        let p = self.pending.get(k).filter(|p| p.version == version)?;
        p.siblings.get(d - p.depth).copied()
    }
    /// R_d of the union of a page's keys `old` and of `new`, which is not empty.
    fn merged(&self, old: &[Dg], new: &[Dg], version: u64, d: usize) -> Dg {
        if old.len() <= 1 {
            return root_at(&sorted(&[old, new].concat()), d);
        }
        let ((a, b), (x, y)) = (split(old, d), split(new, d));
        let side = |o: &[Dg], n: &[Dg]| {
            if n.is_empty() {
                self.cached(&new[0], version, d).unwrap_or_else(|| root_at(o, d + 1))
            } else {
                self.merged(o, n, version, d + 1)
            }
        };
        node(&side(a, x), &side(b, y))
    }
    fn file(&mut self, r: Ref, keys: &[Dg], d: usize, write: bool) -> (Ref, Dg) {
        if keys.is_empty() {
            return (r, self.hash(r));
        }
        if r < PAGE {
            let (kids, (a, b)) = (self.inner[r as usize].kids, split(keys, d));
            let (x, y) = (self.file(kids[0], a, d + 1, write), self.file(kids[1], b, d + 1, write));
            let hash = node(&x.1, &y.1);
            if write {
                self.inner[r as usize] = Inner { hash, kids: [x.0, y.0] };
            }
            return (r, hash);
        }
        let empty = Page::default();
        let page = if r == EMPTY { &empty } else { &self.pages[(r - PAGE) as usize] };
        let fits = page.keys.len() + keys.len() <= self.cap;
        if !write || fits {
            let hash = self.merged(&page.keys, keys, page.version, d);
            if !write {
                return (r, hash);
            }
            let all = join(self.take_page(r), keys);
            return (self.new_page(all, hash), hash);
        }
        let all = join(self.take_page(r), keys);
        let r = self.build(&all, d);
        (r, self.hash(r))
    }
    fn remove(&mut self, r: Ref, keys: &[Dg], d: usize) -> Ref {
        if keys.is_empty() {
            return r;
        }
        if r >= PAGE {
            let mut all = self.take_page(r);
            let n = all.len();
            all.retain(|k| keys.binary_search_by(|x| order(x, k)).is_err());
            assert_eq!(n, all.len() + keys.len(), "undo of keys that are not filed");
            all.shrink_to_fit();
            let hash = root_at(&all, d);
            return self.new_page(all, hash);
        }
        let (kids, (a, b)) = (self.inner[r as usize].kids, split(keys, d));
        let kids = [self.remove(kids[0], a, d + 1), self.remove(kids[1], b, d + 1)];
        let size = |k: Ref| match k {
            EMPTY => 0,
            k if k >= PAGE => self.pages[(k - PAGE) as usize].keys.len(),
            _ => self.cap,
        };
        let total = size(kids[0]) + size(kids[1]);
        let hash = match total {
            0 => Z,
            1 => self.hash(kids[(kids[0] == EMPTY) as usize]),
            _ => node(&self.hash(kids[0]), &self.hash(kids[1])),
        };
        if total > self.cap / 2 {
            self.inner[r as usize] = Inner { hash, kids };
            return r;
        }
        // Stored inner nodes always lie over at least two keys.
        self.free_inner.push(r);
        let all = [self.take_page(kids[0]), self.take_page(kids[1])].concat();
        self.new_page(all, hash)
    }
}

fn join(mut old: Vec<Dg>, new: &[Dg]) -> Vec<Dg> {
    old.reserve_exact(new.len());
    for k in new {
        let i = old.partition_point(|x| order(x, k).is_lt());
        old.insert(i, *k);
    }
    old
}

enum Src<'a> {
    Node(&'a Holder, Ref),
    Keys { h: &'a Holder, keys: &'a [Dg], version: u64, depth: usize, known: Option<Dg> },
}

impl Source for Src<'_> {
    fn open(self, block: &[Dg], d: usize) -> Result<[Self; 2], Option<Dg>> {
        let (h, keys, version) = match self {
            Src::Node(_, EMPTY) => return Err(None),
            Src::Node(h, r) if r < PAGE => return Ok(h.inner[r as usize].kids.map(|k| Src::Node(h, k))),
            Src::Node(h, r) => (h, &h.pages[(r - PAGE) as usize].keys[..], h.pages[(r - PAGE) as usize].version),
            Src::Keys { h, keys, version, .. } => (h, keys, version),
        };
        if keys.len() <= 1 {
            return Err(keys.first().copied());
        }
        let (l, r) = split(keys, d);
        let (beside, side) = (h.cached(&block[0], version, d), bit(&block[0], d));
        let kid = |keys, known| Src::Keys { h, keys, version, depth: d + 1, known };
        Ok([kid(l, beside.filter(|_| side)), kid(r, beside.filter(|_| !side))])
    }
    fn hash(&self) -> Dg {
        match self {
            Src::Node(h, r) => h.hash(*r),
            Src::Keys { keys, depth, known, .. } => known.unwrap_or_else(|| root_at(keys, *depth)),
        }
    }
}
