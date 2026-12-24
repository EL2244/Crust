//! The prover of Dense (aggregate-inner-proof.md, section 1): batched grand products by sumcheck, from the
//! roots of product trees down to their leaves, in h mod 2 binary layers and then layers of arity 4.
//!
//! A tree over the bits of words (ProductTrees::build) has a leaf for each bit, and its prover stops at the
//! nibbles, which Bottom takes (crate::lattice::bottom). Trees with explicit leaves (ProductTrees::dense and
//! above) go down to the leaves themselves.
//!
//! Position p = 16 j + t is nibble t of word j, and a node of height h covers 2^h positions, the low bits
//! pairing first. There is one tree for each row index. Rows are held eight to a vector (E8), and absent
//! positions count as one.

use crate::boolean::field::E;
use crate::boolean::field::eq_table;
use crate::boolean::simd::*;
use crate::boolean::transcript::Prover;
use crate::lattice::claims::ABSENT;
use crate::lattice::claims::Bits;
use crate::lattice::claims::NibClaim;
use crate::lattice::pool::Scratch;
use crate::lattice::pool::{self};
use crate::lattice::products::Acc;
use crate::lattice::products::ED;
use crate::lattice::products::Pending;
use crate::lattice::products::mul;
use crate::lattice::products::start;

mod binary;
mod kernels;
mod quad;
pub use crate::lattice::claims::LevelClaim;
pub use crate::lattice::claims::schedule;
use kernels::*;

/// The claim on the nibble level of a tree over bits, with the four low position coordinates taken as the
/// nibble's and the others as the word's.
fn to_nib(c: LevelClaim) -> NibClaim {
    NibClaim { row: c.row, nib: c.pos[..4].to_vec(), word: c.pos[4..].to_vec(), value: c.value }
}
/// Whether a pass whose largest output holds this many vectors writes past the caches, which it would leave
/// before the output is read again. Such a pass streams its stores.
fn past_caches(vectors: usize) -> bool {
    vectors >= 1 << 18
}
/// A batch of product trees, one for each row index, over the bits of words or over explicit leaves.
/// Level h holds the nodes that cover 2^h positions. The levels base..=top are stored as [chunk of
/// parents][row vector][parent][side], so that the two children of a node lie side by side.
pub struct ProductTrees<'a> {
    /// log2 of the row indices.
    log_rows: usize,
    /// The level of the roots: the trees are cut there, into 2^cut roots for each row.
    top: usize,
    /// The lowest stored level: 2 for trees over bits, whose lower levels come from the nibble tables, and 0
    /// for explicit leaves.
    base: usize,
    /// The nodes of each level that cover a present leaf, with their children.
    ix: Index,
    /// slot[h][k]: the storage slot of node ix.ids[h][k], which is 2 (its parent's place) + its side.
    slot: Vec<Vec<u32>>,
    /// The stored levels base..=top.
    levels: Vec<Scratch>,
    /// The bit columns of the kept words: one u64 for each row.
    cols: Vec<&'a [u64]>,
    /// The 16 nibble tables of each class, two vectors each.
    tabs: Scratch,
    /// The class of each kept word. Words of one class have equal leaves and share their tables.
    cls: Vec<u32>,
    /// For each kept word, the bits that some row sets over a leaf other than one.
    live: Vec<u64>,
    /// The byte tables, where they pay for themselves.
    by: Option<Bytes>,
}
/// The byte tables of every class, and the runs of words below one root grouped where they read the same
/// tables.
struct Bytes {
    /// The eight tables of 256 entries of each class.
    tabs: Scratch,
    /// The runs, as (words in the run, [(place of its first word, its root)]), the most common first.
    shapes: Vec<(usize, Vec<(usize, usize)>)>,
    /// The word at each kept place.
    wid: Vec<usize>,
    /// log2 of the words below one root.
    seg_log: usize,
}
/// Splits q row vectors into nb blocks of q / nb: about two tasks a thread over nch chunks, each with at
/// least GRAIN pairs of a place and a row vector. It returns nb and q / nb.
fn split(nch: usize, cx: usize, q: usize) -> (usize, usize) {
    let nb = (2 * pool::threads())
        .div_ceil(nch)
        .next_power_of_two()
        .min((q * cx / GRAIN).max(1).next_power_of_two())
        .min(q);
    (nb, q / nb)
}
/// The least work of a task, in pairs of a place and a row vector.
const GRAIN: usize = 32;
/// The refusal of trees with explicit leaves whose shape does not fit.
const DENSE: &str = "dense: log_rows in 3..64, ids strictly increasing and below 2^log_leaves, fewer than 2^32 - 1 of them, one leaf vector per id and row group";
/// The nodes of each level of a batch of trees that cover a present leaf, with their children.
#[derive(Default)]
struct Index {
    /// ids[h]: the nodes of level h that cover a present leaf, rising.
    ids: Vec<Vec<u32>>,
    /// kids[h][k]: the places in ids[h - 1] of the two children of ids[h][k], or ABSENT for a child that
    /// covers no present leaf.
    kids: Vec<Vec<[u32; 2]>>,
    /// slot[h][k]: the storage slot of ids[h][k] below its parent, 2 (the parent's place) + its side.
    slot: Vec<Vec<u32>>,
}
impl Index {
    /// The index over the nodes of level from, up to level full. Up to level whole every node has both
    /// children, so the places there pair up in order.
    fn new(from: usize, nodes: Vec<u32>, whole: usize, full: usize) -> Index {
        let mut s = Index { ids: vec![vec![]; from], kids: vec![vec![]; from + 1], slot: vec![vec![]; from] };
        s.ids.push(nodes);
        for h in from + 1..=full {
            if h <= whole {
                let n = s.ids[h - 1].len() as u32;
                s.ids.push(s.ids[h - 1].iter().step_by(2).map(|c| c >> 1).collect());
                s.kids.push((0..n / 2).map(|k| [2 * k, 2 * k + 1]).collect());
                s.slot.push(if h + 1 >= whole { (0..n).collect() } else { vec![] });
                continue;
            }
            let (mut id, mut kd, mut sl) = (Vec::<u32>::new(), Vec::<[u32; 2]>::new(), vec![]);
            for (k, c) in s.ids[h - 1].iter().enumerate() {
                if id.last() != Some(&(c >> 1)) {
                    id.push(c >> 1);
                    kd.push([ABSENT; 2]);
                }
                kd.last_mut().unwrap()[(c & 1) as usize] = k as u32;
                sl.push(2 * (id.len() as u32 - 1) + (c & 1));
            }
            s.ids.push(id);
            s.kids.push(kd);
            s.slot.push(sl);
        }
        s
    }
}
impl<'a> ProductTrees<'a> {
    /// The nibble table of nibble place k, which is 16 j + t for nibble t of the kept word j.
    #[inline(always)]
    fn tab(&self, k: usize) -> *const Tab {
        // SAFETY: k >> 4 is a kept word, whose class is below the number of classes, and tabs holds 16 tables
        // for each class.
        unsafe {
            (self.tabs.ptr() as *const Tab).add(16 * *self.cls.get_unchecked(k >> 4) as usize + (k & 15))
        }
    }
    /// The eight byte tables of the kept word j. Its callers run only on trees that have byte tables.
    #[inline(always)]
    fn btab(&self, j: usize) -> *const BTab {
        // SAFETY: the callers run only where by is Some, and cls[j] names a class whose eight tables by.tabs
        // holds.
        unsafe {
            (self.by.as_ref().unwrap_unchecked().tabs.ptr() as *const BTab)
                .add(8 * *self.cls.get_unchecked(j) as usize)
        }
    }
    /// The number of row vectors: eight rows each.
    fn nvec(&self) -> usize {
        1 << (self.log_rows - 3)
    }
    /// The parents in one chunk of level h's storage: 64 at level 0, 32 at level 1 and 16 above.
    fn cx(h: usize) -> usize {
        (64 >> h.min(6)).max(16)
    }
    /// The address of slot s, which is 2 (the parent's place) + side, of level h in row vector v.
    #[inline(always)]
    fn addr(&self, h: usize, s: usize, v: usize) -> *mut E8 {
        let c = 2 * Self::cx(h);
        // SAFETY: shape sized level h for every slot of its nodes and every row vector, and the callers pass
        // such s and v.
        unsafe { self.levels[h - self.base].ptr().add((((s / c) << (self.log_rows - 3)) + v) * c + s % c) }
    }
    /// Sizes the index and the stored levels for these leaf ids, with the trees' full height full.
    fn shape(mut self, leaves: Vec<u32>, full: usize) -> Self {
        self.ix = Index::new(0, leaves, if self.base > 0 { 4 } else { 0 }, full);
        self.slot = (0..self.top)
            .map(|h| self.ix.slot[h].clone())
            .chain([(0..self.ix.ids[self.top].len() as u32).collect()])
            .collect();
        for h in self.base..=self.top {
            let len = if h == self.top { self.slot[h].len() } else { 2 * self.ix.ids[h + 1].len() };
            self.levels.push(Scratch::new(
                // A tree over bits reads nothing of level 3, nor of level 5 where it grows from level 6, so
                // those take one vector.
                if self.base > 0 && (h == 3 || h == 5 && self.first_grown() == 6) {
                    1
                } else {
                    // Checked, so that a size that does not fit refuses here instead of wrapping.
                    len.next_multiple_of(2 * Self::cx(h))
                        .checked_mul(self.nvec())
                        .expect("level larger than the address space")
                },
            ));
        }
        self
    }
    /// The level from which grow fills a tree over bits. Layers of arity 4 read only even levels below the
    /// top, so a build from byte tables multiplies on to level 6 and stores nothing of level 5.
    fn first_grown(&self) -> usize {
        if self.by.is_some() && self.top >= 6 { 6 } else { 4 }
    }
    /// Fills the levels above from, each node the product of its two children. The slot of an absent child is
    /// set to one.
    fn grow(self, from: usize) -> Self {
        let nv = self.nvec();
        for h in from..self.top {
            let (kd, cx, sl) = (&self.ix.kids[h + 1], Self::cx(h), &self.slot[h + 1]);
            let nch = kd.len().div_ceil(cx);
            let (nb, bl) = split(nch, (cx.min(kd.len()) / 8).max(1), nv);
            pool::run(nch * nb, kd.len() * nv >= 512, &|k| {
                for v in k % nb * bl..(k % nb + 1) * bl {
                    let x0 = k / nb * cx;
                    let p = self.addr(h, 2 * x0, v);
                    for x in x0..kd.len().min(x0 + cx) {
                        // SAFETY: a task writes the parents of its chunk, in its row vectors, and their
                        // children's slots, which no other task touches; each address lies in a level that
                        // shape sized.
                        unsafe {
                            ahead(p.add(2 * (x - x0)));
                            ahead(p.add(2 * (x - x0) + 1));
                            let (a, b) = (p.add(2 * (x - x0)), p.add(2 * (x - x0) + 1));
                            *self.addr(h + 1, sl[x] as usize, v) = if kd[x][0] == ABSENT {
                                *a = one8();
                                *b
                            } else if kd[x][1] == ABSENT {
                                *b = one8();
                                *a
                            } else {
                                mul(*a, *b)
                            }
                        }
                    }
                }
            });
        }
        self
    }
    /// The trees over the bits of the words of bits, with 64 leaves a word in g (the factor of each bit that
    /// is set), cut into 2^cut roots for each row.
    pub fn build(bits: Bits<'a>, g: &[E], cut: usize) -> ProductTrees<'a> {
        // The shifts by log_rows and by 64 << log_words size the levels, and the leaf ids 16 v + t are u32,
        // which bounds log_words by 28.
        assert!(
            bits.log_rows >= 3
                && bits.log_rows < 64
                && bits.log_words <= 28
                && cut <= bits.log_words
                && g.len() == 64 << bits.log_words
        );
        let words: Vec<usize> = (0..1 << bits.log_words).filter(|v| bits.map[*v] != ABSENT).collect();
        assert!(!words.is_empty());
        let cols: Vec<&[u64]> = words.iter().map(|v| bits.word(*v).unwrap()).collect();
        let (nw, nv) = (words.len(), 1usize << (bits.log_rows - 3));
        // Words with equal leaves form a class and share tables. A word joins the first word with its short
        // key if all their leaves agree, and stands alone if not, which costs tables and moves no value.
        let leaves = |j: usize| &g[64 * words[j]..64 * words[j] + 64];
        let mut seen = crate::det::HashMap::<u64, usize>::default();
        let like: Vec<usize> = (0..nw)
            .map(|j| {
                let key = (0..4).fold(0u64, |a, i| a.rotate_left(17) ^ leaves(j)[21 * i].0[0]);
                *seen.entry(key).or_insert(j)
            })
            .collect();
        let same = pool::map(nw, nw >= 64, |j| like[j] != j && leaves(like[j]) == leaves(j));
        let (mut first, mut cls) = (Vec::<&[E]>::new(), Vec::<u32>::with_capacity(nw));
        for j in 0..nw {
            cls.push(if same[j] { cls[like[j]] } else { first.len() as u32 });
            if !same[j] {
                first.push(leaves(j))
            }
        }
        let nc = first.len();
        // A word whose set bits meet only leaves of one multiplies by one, so it is left out as an absent
        // word is, though one word is always kept.
        let open = |l: &[E]| (0..64).fold(0u64, |a, b| a | ((l[b] != E::ONE) as u64) << b);
        let open = pool::map(nc, nc >= 64, |c| open(first[c]));
        let live = pool::map(nw, nw >= 64, |j| {
            let (all, mut set) = (open[cls[j] as usize], 0);
            let mut parts = cols[j].chunks(64);
            while let Some(part) = parts.next().filter(|_| set != all) {
                set |= part.iter().fold(0, |a, x| a | x) & all
            }
            set
        });
        let kept: Vec<usize> = (0..nw).filter(|j| live[*j] != 0).collect();
        let kept = if kept.is_empty() { vec![0] } else { kept };
        let (words, cols): (Vec<usize>, Vec<&[u64]>) = kept.iter().map(|j| (words[*j], cols[*j])).unzip();
        let (cls, live): (Vec<u32>, Vec<u64>) = kept.iter().map(|j| (cls[*j], live[*j])).unzip();
        let nw = kept.len();
        let tabs = Scratch::new(32 * nc);
        let tp = SyncPtr(tabs.ptr() as *mut Tab);
        let nch = nw.div_ceil(8);
        let (nb, bl) = split(nch, 8, nv);
        pool::run(nc.div_ceil(8), nc > 64, &|t| {
            for c in 8 * t..nc.min(8 * t + 8) {
                // SAFETY: task t fills the 16 tables of each class 8 t..8 t + 8, and tabs holds 16 tables for
                // each of the nc classes.
                unsafe {
                    let p = tp.get().add(16 * c);
                    Tab::eight(&first[c][..32], p);
                    Tab::eight(&first[c][32..], p.add(8))
                }
            }
        });
        let ids = words.iter().flat_map(|v| (0..16).map(move |t| (16 * v + t) as u32)).collect();
        let seg_log = bits.log_words - cut;
        // The runs of words below one root whose classes and low word bits agree read the same byte tables.
        let mut shapes: Vec<(usize, Vec<(usize, usize)>)> = vec![];
        let key = |j: usize| (cls[j], words[j] & ((1 << seg_log) - 1));
        let mut j = 0;
        while j < nw {
            let n = words[j..].iter().take_while(|v| **v >> seg_log == words[j] >> seg_log).count();
            let me = (j, words[j] >> seg_log);
            match shapes.iter_mut().find(|s| s.0 == n && (0..n).all(|k| key(s.1[0].0 + k) == key(j + k))) {
                Some(s) => s.1.push(me),
                None => shapes.push((n, vec![me])),
            }
            j += n;
        }
        // Byte tables pay where many row vectors read few runs.
        let by =
            (bits.log_rows >= 9 && nw * nv >= 256 * shapes.iter().map(|s| s.0).sum::<usize>()).then(|| {
                let t = Scratch::new((8 * nc * size_of::<BTab>()).div_ceil(size_of::<E8>()));
                let p = SyncPtr(t.ptr() as *mut BTab);
                pool::run(nc, true, &|c| {
                    for k in 8 * c..8 * c + 8 {
                        // SAFETY: task c fills the eight byte tables of class c from its 16 nibble tables,
                        // both inside buffers sized for nc classes.
                        unsafe {
                            BTab::fill(p.get().add(k), &*tp.get().add(2 * k), &*tp.get().add(2 * k + 1), !0)
                        }
                    }
                });
                shapes.sort_by_key(|s| usize::MAX - s.1.len());
                Bytes { tabs: t, shapes, wid: words.clone(), seg_log }
            });
        let s = ProductTrees {
            log_rows: bits.log_rows,
            top: bits.log_words + 4 - cut,
            base: 2,
            ix: Default::default(),
            slot: vec![],
            levels: vec![],
            cols,
            tabs,
            cls,
            live,
            by,
        }
        .shape(ids, bits.log_words + 4);
        let nt = past_caches(4 * nw * nv);
        if s.by.is_some() {
            let up = s.first_grown();
            // A task takes the words below one node of level up, so that its writes for a row vector lie
            // together. Tasks that share byte tables follow each other.
            let mut tasks: Vec<(usize, usize, usize)> = vec![];
            for (k, below) in words.chunk_by(|a, b| a >> (up - 4) == b >> (up - 4)).enumerate() {
                let first = tasks.last().map_or(0, |t| t.2);
                tasks.push((k, first, first + below.len()))
            }
            tasks.sort_by_key(|t| s.cls[t.1]);
            // SAFETY: a word, the slot of its absent sibling and the node above them belong to one task, so
            // tasks write disjoint slots of the levels that shape sized, and each task ends its streamed
            // stores with a fence. The loads take row vector v mod nv of a column, look reads offsets up to
            // index 31 of a vector's 32, and by.tabs was filled whole.
            pool::run(tasks.len(), true, &|t| unsafe {
                let (k, first, end) = tasks[t];
                let (mut two, mut three, mut four) = ([E8::zero(); 4], [[E8::zero(); 2]; 4], [one8(); 4]);
                // The offsets are made one row vector ahead, since a load of a part of a vector just stored
                // waits for the store.
                let ahead =
                    |j: usize, v: usize| offsets(load(s.cols[j].as_ptr().add(8 * (v % nv))), s.live[j]);
                let mut ix = [[[zero(); 2]; 4]; 2];
                (first..end).for_each(|j| ix[0][j - first] = ahead(j, 0));
                for v in 0..nv {
                    (first..end).for_each(|j| ix[!v & 1][j - first] = ahead(j, v + 1));
                    let at = |j: usize, k: usize| {
                        (&raw const ix[v & 1][j - first][k & 1] as *const u16).add(k / 2)
                    };
                    let of = |j: usize, k: usize| look([s.btab(j).add(k)], [at(j, k)]);
                    // One chain of products for the words of a row vector, each step reduced beside the next.
                    let mut w = start(of(first, 0), of(first, 1), (), &mut two[0]);
                    for j in first..end {
                        w = start(of(j, 2), of(j, 3), w, &mut two[0]);
                        w = start(of(j, 4), of(j, 5), w, &mut two[1]);
                        w = start(of(j, 6), of(j, 7), w, &mut two[2]);
                        w = start(two[0], two[1], w, &mut two[3]);
                        w = start(two[2], two[3], w, &mut three[j - first][0]);
                        put(s.addr(2, 4 * j, v), &two, nt);
                        w = if j + 1 < end {
                            start(of(j + 1, 0), of(j + 1, 1), w, &mut three[j - first][1])
                        } else {
                            w.end(&mut three[j - first][1]);
                            start(three[0][0], three[0][1], (), &mut two[0])
                        }
                    }
                    for j in 1..end - first {
                        w = start(three[j][0], three[j][1], w, &mut four[j - 1])
                    }
                    w.end(&mut four[end - first - 1]);
                    for j in first..end {
                        let sl = s.slot[4][j] as usize;
                        put(s.addr(4, sl, v), &four[j - first..][..1], nt);
                        if up == 6 && s.ix.kids[5][sl / 2].contains(&ABSENT) {
                            put(s.addr(4, sl ^ 1, v), &[one8()], nt)
                        }
                    }
                    if up == 6 {
                        *s.addr(6, s.slot[6][k] as usize, v) = match end - first {
                            1 => four[0],
                            2 => mul(four[0], four[1]),
                            3 => mul(mul(four[0], four[1]), four[2]),
                            _ => {
                                let w = start(four[0], four[1], (), &mut two[0]);
                                start(four[2], four[3], w, &mut two[0]).end(&mut two[1]);
                                mul(two[0], two[1])
                            }
                        }
                    }
                }
                if nt {
                    _mm_sfence()
                }
            });
            return s.grow(up);
        }
        // Without byte tables, the nibble tables give levels 1 and 2, and products give levels 3 and 4.
        pool::run(nch * nb, nw * nv >= 64, &|k| {
            for v in k % nb * bl..(k % nb + 1) * bl {
                for j in k / nb * 8..nw.min(k / nb * 8 + 8) {
                    // SAFETY: task k writes the slots of its words in its row vectors, which no other task
                    // touches, and loads row vector v of a kept column.
                    unsafe {
                        let t = s.tab(16 * j);
                        let mut w = load(s.cols[j].as_ptr().add(8 * v));
                        macro_rules! q {
                            ($y:expr) => {{
                                let p = t.add(4 * $y);
                                let (a, b) = (pair(p, w), pair(p.add(2), _mm512_srli_epi64::<8>(w)));
                                w = _mm512_srli_epi64::<16>(w);
                                mul(a, b)
                            }};
                        }
                        let a = [q!(0), q!(1), q!(2), q!(3)];
                        put(s.addr(2, 4 * j, v), &a, nt);
                        let b = [mul(a[0], a[1]), mul(a[2], a[3])];
                        *s.addr(4, s.slot[4][j] as usize, v) = mul(b[0], b[1]);
                    }
                }
                if nt {
                    _mm_sfence()
                }
            }
        });
        s.grow(4)
    }
    /// Trees with explicit leaves: leaf ids[k] of the rows 8 v..8 v + 7 is leaf(k, v), and every other leaf
    /// is one. The ids rise and lie below 2^log_leaves, and the roots are at level log_leaves - cut.
    pub(crate) fn dense(
        log_rows: usize,
        log_leaves: usize,
        cut: usize,
        ids: Vec<u32>,
        leaf: impl Fn(usize, usize) -> E8 + Sync,
    ) -> ProductTrees<'static> {
        // The shift and the product are checked, and so is the rule on ids, since a repeated id would make
        // two of grow's tasks write one slot.
        assert!(
            (3..64).contains(&log_rows)
                && log_leaves <= 32
                && !ids.is_empty()
                && cut <= log_leaves
                && ids.len().checked_mul(1 << (log_rows - 3)).is_some()
                && ids.windows(2).all(|w| w[0] < w[1])
                && u64::from(ids[ids.len() - 1]) < 1u64 << log_leaves
                && ids.len() < u32::MAX as usize,
            "{DENSE}"
        );
        let s = ProductTrees {
            log_rows,
            top: log_leaves - cut,
            base: 0,
            ix: Default::default(),
            slot: vec![],
            levels: vec![],
            cols: vec![],
            tabs: Scratch::new(0),
            cls: vec![],
            live: vec![],
            by: None,
        }
        .shape(ids, log_leaves);
        let (nv, sl) = (s.nvec(), &s.slot[0]);
        let nch = sl.len().div_ceil(64);
        let (nb, bl) = split(nch, sl.len().min(64), nv);
        pool::run(nch * nb, sl.len() * nv >= 512, &|t| {
            for v in t % nb * bl..(t % nb + 1) * bl {
                for k in t / nb * 64..sl.len().min(t / nb * 64 + 64) {
                    // SAFETY: shape sized level 0 for every slot of slot[0] and every row vector, and each
                    // pair (k, v) belongs to one task.
                    unsafe { *s.addr(0, sl[k] as usize, v) = leaf(k, v) }
                }
            }
        });
        s.grow(0)
    }
    /// Trees with a leaf at each position, given as roots gives its values: position x of row r at x <<
    /// log_rows | r. They continue a batch that was cut, so that Dense can run in two parts.
    pub fn above(log_rows: usize, leaves: &[E]) -> ProductTrees<'static> {
        let log_leaves = (leaves.len() >> log_rows.min(63)).max(1).ilog2() as usize;
        let ids = (0..1u64 << log_leaves).map(|x| x as u32).collect();
        assert!((3..64).contains(&log_rows) && leaves.len() == 1 << (log_rows + log_leaves), "{DENSE}");
        let leaves = pack(leaves);
        let leaves = &leaves[..];
        Self::dense(log_rows, log_leaves, 0, ids, |k, v| leaves[(k << (log_rows - 3)) + v])
    }
    /// The roots, root x of row r at x << log_rows | r. A root over no present leaf is one.
    pub fn roots(&self) -> Vec<E> {
        let (n, nv) = (self.log_rows, self.nvec());
        let ids = &self.ix.ids[self.top];
        let blocks = 1 << (n - 3 + self.ix.ids.len() - 1 - self.top);
        let block = |b: usize| match ids.binary_search(&((b / nv) as u32)) {
            // SAFETY: k is a place of the top level and b mod nv a row vector, both inside the level that
            // shape sized.
            Ok(k) => unsafe { *self.addr(self.top, k, b % nv) },
            Err(_) => one8(),
        };
        crate::boolean::tables::blocks(blocks, block)
    }
    /// Dense (aggregate-inner-proof.md, section 1): from a claim on the roots to one on the leaves, in h mod
    /// 2 binary layers and then layers of arity 4. It consumes the stored levels, which it folds in place.
    pub fn prove_dense(self, tr: &mut Prover, root: &LevelClaim) -> LevelClaim {
        let (mut c, mut h) = (root.clone(), self.top);
        for s in schedule(self.top) {
            h -= s;
            tr.draw_map();
            c = if s == 2 { self.quad(tr, h, &c) } else { self.layer(tr, h, &c) }
        }
        c
    }
    /// prove_dense for trees over bits, whose claim then lies on the nibbles, which Bottom takes.
    pub fn prove(self, tr: &mut Prover, root: &LevelClaim) -> NibClaim {
        to_nib(self.prove_dense(tr, root))
    }
}
/// Writes a at p, past the caches if nt.
///
/// # Safety
/// p is aligned to 64 bytes and has room for a, no other thread touches that room, and if nt the writing
/// thread runs a store fence before another thread reads it.
#[inline(always)]
unsafe fn put(p: *mut E8, a: &[E8], nt: bool) {
    // SAFETY: as the caller promises.
    unsafe {
        for (i, e) in a.iter().enumerate() {
            if nt {
                for l in 0..ED {
                    _mm512_stream_si512((p.add(i) as *mut V).add(l) as *mut _, e.0[l])
                }
            } else {
                *p.add(i) = *e
            }
        }
    }
}
/// Prefetches the element 16 places on from p.
///
/// # Safety
/// The target has the vector features of crate::boolean::simd. The address is made with wrapping arithmetic,
/// and a prefetch reads nothing.
#[inline(always)]
unsafe fn ahead(p: *const E8) {
    for l in 0..ED {
        _mm_prefetch::<_MM_HINT_T0>((p.wrapping_add(16) as *const i8).wrapping_add(64 * l))
    }
}
/// The least work, in products of vectors, that is worth splitting among threads.
const BIG: usize = 128;
/// Packs values into row vectors, eight to a vector.
pub fn pack(v: &[E]) -> Scratch {
    let mut b = Scratch::new(v.len() / 8);
    for (o, c) in b.iter_mut().zip(v.as_chunks::<8>().0) {
        *o = E8::from_slice(c);
    }
    b
}
