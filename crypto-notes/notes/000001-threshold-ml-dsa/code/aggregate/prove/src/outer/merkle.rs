//! The trees of the opening: the commitment of a matrix by the additive code and a tree of hashes, and its openings
//! (aggregate-proof-system.md, sections 3 and 7.2, and moraine-tree.md, section 2).
use super::hash::Digest8;
use super::hash::Salt;
use super::hash::hash8_salted;
use super::hash::node8x2_salted;
use crate::outer::field::kmul;
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::ntt::layers;
use crate::outer::ntt::layers_from;
use crate::outer::ntt::layers_to;
use crate::outer::ntt::low_layers;
use crate::outer::ntt::omega;
use crate::outer::ntt::tables;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use crate::outer::sha_lanes::KeyedTree;
use crate::outer::sha_lanes::keyed_placed8;
use crate::outer::simd::K8;
use crate::outer::simd::K8W;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// A committed matrix of 2^(n + rate) rows of wd words. Only the state after the upper layers of the transform and the
/// upper tree are stored; an opening recomputes the rest for one small subtree.
pub struct Tree {
    n: usize,
    wd: usize,
    /// wd rounded up to even, since the low layers take columns in pairs; the extra column is zero and never hashed.
    wp: usize,
    /// mid holds chunks of 2^held rows with their lower layers still to run; with held = n it is the message.
    held: usize,
    how: How,
    mid: Buf<K8>,
    /// Index bits that each step up the tree consumes, from the leaves.
    steps: Vec<usize>,
    /// The first low steps are recomputed by an opening.
    low: usize,
    /// `top[i]` holds the nodes after low + i steps, eight to a block; the last entry is the cap.
    top: Vec<Vec<Digest8>>,
    capb: usize,
}
/// The hash of a tree's leaves and nodes.
#[derive(Clone, Copy, Debug)]
pub enum How {
    /// The inner hash under these domains (row, node), this tag and this salt.
    Keccak12 {
        /// The domains of rows and of nodes.
        doms: [u64; 2],
        /// The tag.
        tag: u64,
        /// The salt.
        salt: Salt,
    },
    /// The outer hash under a proof's key, for the binary tree with this number and width of digests. Each call names
    /// its position.
    Keyed(KeyedTree),
}
/// The indices first to first + 7.
#[inline(always)]
fn run8(first: usize) -> K8 {
    K8::from_array(core::array::from_fn(|l| (first + l) as u64))
}
impl How {
    /// The leaves of eight rows in a row, from index first on.
    #[inline]
    fn leaves(self, first: usize, m: &[K8]) -> Digest8 {
        match self {
            How::Keccak12 { doms, tag, salt } => hash8_salted(m, doms[0], tag, &salt),
            How::Keyed(t) => keyed_placed8(&t, 0, run8(first), m.len(), |k| m[k]),
        }
    }
}
/// Where a list of nodes lies in its tree: their height, and the index of the first.
type At = (usize, usize);
/// Block i of the parents of d, which lie at 'up'. With fewer than eight parents the upper lanes are meaningless.
#[inline]
fn parent(d: &[Digest8], i: usize, step: usize, how: How, up: At) -> Digest8 {
    let at = |j: usize| &d[((i << step) + j).min(d.len() - 1)];
    let (dom, tag, salt) = match how {
        How::Keccak12 { doms, tag, salt } => (doms[1], tag, salt),
        How::Keyed(t) => {
            // Lanes 2 j and 2 j + 1 of the sixteen children are parent j's.
            let side =
                [_mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1)];
            let (a, b, n) = (at(0), at(1), t.digest_words);
            return keyed_placed8(&t, up.0, run8(up.1 + 8 * i), 2 * n, |k| {
                let (right, w) = if k < n { (0, k) } else { (1, k - n) };
                K8(_mm512_permutex2var_epi64(a[w].0, side[right], b[w].0))
            });
        }
    };
    node8x2_salted(at(0), at(1), dom, tag, &salt)
}
fn parents(d: &[Digest8], step: usize, how: How, up: At) -> Vec<Digest8> {
    let n = (d.len() >> step).max(1);
    if n >= 128 {
        (0..n).into_par_iter().with_min_len(16).map(|i| parent(d, i, step, how, up)).collect()
    } else {
        (0..n).map(|i| parent(d, i, step, how, up)).collect()
    }
}
thread_local! { static S: core::cell::RefCell<Vec<K8>> = const { core::cell::RefCell::new(Vec::new()) } }
/// Per-thread working memory; f must not start parallel work.
fn scratch(n: usize, f: impl FnOnce(&mut [K8])) {
    S.with_borrow_mut(|s| {
        if s.len() < n {
            s.resize(n, K8::zero())
        }
        f(&mut s[..n])
    })
}
fn pick(d: &[Digest8], i: usize) -> Digest {
    d[i / 8].map(|k| k.to_array()[i % 8])
}
impl Tree {
    /// Commits a matrix under either hash: src(c, b) is block b of column c.
    pub fn commit_how(
        n: usize,
        rate: usize,
        wd: usize,
        capb: usize,
        how: How,
        src: impl Fn(usize, usize) -> K8 + Sync,
    ) -> Tree {
        // n + rate <= MAX_LOG and wd < 2^20 keep every size below (wp << (n + rate + 3) and the buffers) inside a word,
        // so that no shift wraps. n and rate are bounded one at a time before they are added, since their sum could
        // wrap.
        assert!(
            n >= 3
                && n <= crate::outer::MAX_LOG
                && rate <= crate::outer::MAX_LOG - n
                && capb <= n + rate
                && wd >= 1
                && wd < 1 << 20,
            "tree shape n {n} rate {rate} wd {wd} capb {capb}"
        );
        assert!(
            matches!(how, How::Keccak12 { .. }) || n + rate <= 32,
            "a tree under SHA-512 is binary and has at most 2^32 leaves"
        );
        if let (How::Keyed(t), 0, true) = (how, capb, planes::NATIVE) {
            return planes::commit(n, rate, wd, t, src);
        }
        Self::by_columns(n, rate, wd, capb, how, src)
    }
    /// commit_how on shapes that it has checked, with the transform over columns of words.
    fn by_columns(
        n: usize,
        rate: usize,
        wd: usize,
        capb: usize,
        how: How,
        src: impl Fn(usize, usize) -> K8 + Sync,
    ) -> Tree {
        let wp = wd + (wd & 1);
        let fit = ((256usize << 10) / (8 * wp)).max(8).ilog2() as usize;
        let n2 = (if n <= fit + 1 { n } else { fit }).min(n + rate - capb + 3).max(3).min(n);
        let (nl, bc) = (n - n2, 1usize << (n2 - 3));
        let mut msg: Buf<K8> = Buf::pooled(wp << (n - 3));
        let run = 16;
        msg.par_chunks_mut(run * wp).enumerate().for_each(|(i, o)| {
            for j in 0..o.len() / wp {
                for c in 0..wd {
                    o[j * wp + c] = src(c, run * i + j)
                }
                if wp > wd {
                    o[j * wp + wd] = K8::zero()
                }
            }
        });
        let steps = vec![1; n + rate - capb];
        let low = (0..=steps.len()).rfind(|&i| steps[..i].iter().sum::<usize>() <= n2 - 3).unwrap();
        let keep = bc >> steps[..low].iter().sum::<usize>();
        let mut first = vec![[K8::zero(); HW]; keep << (nl + rate)];
        // A small intermediate state is kept for the openings. One above 1 GiB is made a few cosets at a time.
        let whole = nl == 0 || wp << (n + rate + 3) <= 1 << 30;
        let batch = if whole {
            1 << rate
        } else {
            (rayon::current_num_threads() / 8).max(1).next_power_of_two().min(1 << rate)
        };
        let mid: Buf<K8> = if nl == 0 { Buf::none() } else { Buf::pooled((bc * wp * batch) << nl) };
        // From Buf::ptr, not through DerefMut: each round reads mid through Deref (&mid[..]) between its writes through
        // out, and a pointer taken through a &mut [K8] would not stay writable after those reads.
        let out = Shared(mid.ptr());
        let mut g = 2;
        while wp.is_multiple_of(2 * g) && (2 * g) << nl <= 512 {
            g *= 2
        }
        let (ng, lg, len) = (wp / g, g.trailing_zeros(), bc * wp);
        for (round, first) in first.chunks_mut((keep * batch) << nl).enumerate() {
            let co0 = round * batch;
            if nl > 0 {
                (0..bc * ng).into_par_iter().for_each(|job| {
                    scratch((2 * g) << nl, |s| {
                        let ((a, t), bl, c0) = (s.split_at_mut(g << nl), job / ng, job % ng * g);
                        for h in 0..1usize << nl {
                            a[h * g..][..g].copy_from_slice(&msg[(h * bc + bl) * wp + c0..][..g])
                        }
                        for co in 0..batch {
                            // SAFETY: out points to mid, of (bc wp batch) << nl values (nl > 0 here); with co < batch,
                            // bl = job / ng < bc and c0 = (job % ng) g < ng g = wp, the index is below that size.
                            let p = unsafe { out.at(((co << nl) * bc + bl) * wp + c0) };
                            // SAFETY: layers_to calls the closures with i < g << nl. Place at(i) is column c0
                            // + (i mod g) of block bl in chunk i / g of this coset, inside mid and aligned as
                            // K8, and no other job has this block and these columns.
                            let at = |i: usize| unsafe { p.add((i >> lg) * len + (i & (g - 1))) };
                            if whole {
                                layers_to(a, t, g, nl, (co0 + co) << nl, |i, v| unsafe {
                                    _mm512_stream_si512(at(i) as *mut _, v.0)
                                })
                            } else {
                                layers_to(a, t, g, nl, (co0 + co) << nl, |i, v| unsafe { *at(i) = v })
                            }
                        }
                        if whole {
                            _mm_sfence()
                        }
                    })
                })
            }
            first.par_chunks_mut(keep).enumerate().for_each(|(i, out)| {
                scratch(len + bc * HW, |s| {
                    let ((d, h), ch) = (s.split_at_mut(len), (co0 << nl) + i);
                    // SAFETY: h holds bc HW values of K8, and a Digest8 is an array of HW of them.
                    let h: &mut [Digest8] =
                        unsafe { core::slice::from_raw_parts_mut(h.as_mut_ptr() as *mut _, bc) };
                    layers_from(if nl == 0 { &msg } else { &mid[i * len..][..len] }, d, wp, n2 - 3, ch * bc);
                    let next = if nl == 0 {
                        d.as_ptr()
                    } else {
                        mid[(i + 1).min((batch << nl) - 1) * len..].as_ptr()
                    };
                    for (b, blk) in d.chunks_exact_mut(wp).enumerate() {
                        for i in 0..wp {
                            // SAFETY: next starts a run of len = bc wp values, and b wp + i < len.
                            unsafe { _mm_prefetch::<_MM_HINT_T1>(next.add(b * wp + i) as *const i8) }
                        }
                        low_layers(blk, ch * bc + b);
                        h[b] = how.leaves(8 * (ch * bc + b), &blk[..wd]);
                    }
                    let (mut m, mut height) = (bc, 0);
                    for &s in &steps[..low] {
                        (m, height) = (m >> s, height + s);
                        for i in 0..m {
                            h[i] = parent(h, i, s, how, (height, 8 * ch * m))
                        }
                    }
                    out.copy_from_slice(&h[..keep]);
                })
            });
        }
        let (held, mid) = if nl > 0 && whole { (n2, mid) } else { (n, msg) };
        let mut tr = Tree { n, wd, wp, held, how, mid, steps, low, top: Vec::new(), capb };
        tr.top.push(first);
        tr.rise();
        tr
    }
    /// The parents of stored level k.
    fn above(&self, k: usize) -> Vec<Digest8> {
        let height = self.steps[..=self.low + k].iter().sum();
        parents(&self.top[k], self.steps[self.low + k], self.how, (height, 0))
    }
    /// Stores the levels above the first stored one.
    fn rise(&mut self) {
        for k in 0..self.steps.len() - self.low {
            let p = self.above(k);
            self.top.push(p);
        }
    }
    /// The 2^capb cap entries.
    pub fn cap(&self) -> Vec<Digest> {
        (0..1 << self.capb).map(|i| pick(self.top.last().unwrap(), i)).collect()
    }
    /// The root (capb = 0).
    pub fn root(&self) -> Digest {
        assert_eq!(self.capb, 0, "a tree with a cap has no root");
        pick(self.top.last().unwrap(), 0)
    }
    /// For each x, row x followed by its siblings from the leaf up to the cap (for each step of e bits, the 2^e - 1
    /// other children in order).
    pub fn open(&self, xs: &[usize]) -> Vec<Vec<u64>> {
        let wp = self.wp;
        let sr = self.steps[..self.low].iter().sum::<usize>().max(3);
        let (len, m) = (wp << (sr - 3), 1 << (self.held - sr));
        let tabs: Vec<Vec<u64>> = xs
            .par_iter()
            .map(|&x| {
                (sr..self.held).fold(vec![1], |mut t, b| {
                    let u = omega(tables(), x >> b);
                    for i in 0..t.len() {
                        t.push(kmul(t[i], u))
                    }
                    t
                })
            })
            .collect();
        let mut d = vec![K8::zero(); xs.len() * len];
        const G: usize = 8;
        let fold = |src: &[K8], step: usize, n: usize, t: &[u64], out: *mut K8| {
            let mut acc = [K8W::zero(); G];
            for (k, &t) in t.iter().enumerate().skip(1) {
                let (t, s) = (K8::splat(t), &src[k * step..][..n]);
                for i in 0..G {
                    if i < n {
                        acc[i] = acc[i] + t.mul_wide(s[i])
                    }
                }
            }
            for i in 0..n {
                // SAFETY: each caller passes a place in d with n values that no other task writes.
                unsafe { *out.add(i) = acc[i].reduce_add(src[i]) }
            }
        };
        let p = Shared(d.as_mut_ptr());
        if self.held == self.n && m * len > 1 << 13 {
            (0..len.div_ceil(G)).into_par_iter().for_each(|j| {
                scratch(m * G, |s| {
                    let n = G.min(len - j * G);
                    for k in 0..m {
                        s[k * G..][..n].copy_from_slice(&self.mid[k * len + j * G..][..n])
                    }
                    for (q, t) in tabs.iter().enumerate() {
                        // SAFETY: p points to d, of xs.len() len values; q < tabs.len() = xs.len() and j G < len, so
                        // the index is inside d, and this task alone writes its n values from there (tasks differ in
                        // j).
                        let o = unsafe { p.at(q * len + j * G) };
                        if n == G { fold(s, G, G, t, o) } else { fold(s, G, n, t, o) }
                    }
                })
            });
        } else {
            xs.par_iter().zip(&tabs).enumerate().for_each(|(q, (&x, t))| {
                let src =
                    &self.mid[if self.held == self.n { 0 } else { (x >> self.held) * m * len }..][..m * len];
                for j in (0..len).step_by(G) {
                    // SAFETY: p points to d, of xs.len() len values; q < xs.len() and j < len, so the index is inside
                    // d, and only task q writes row q.
                    fold(&src[j..], len, G.min(len - j), t, unsafe { p.at(q * len + j) })
                }
            });
        }
        xs.par_iter().zip(d.par_chunks_mut(len)).map(|(&x, d)| self.path(x, sr, d)).collect()
    }
    fn path(&self, x: usize, sr: usize, d: &mut [K8]) -> Vec<u64> {
        let (wd, wp) = (self.wd, self.wp);
        let base = x >> sr << (sr - 3);
        layers(d, wp, sr - 3, base);
        let mut h: Vec<Digest8> = d
            .chunks_exact_mut(wp)
            .enumerate()
            .map(|(b, blk)| {
                low_layers(blk, base + b);
                self.how.leaves(8 * (base + b), &blk[..wd])
            })
            .collect();
        let loc = x & ((1 << sr) - 1);
        let mut out: Vec<u64> = (0..wd).map(|c| d[loc / 8 * wp + c].to_array()[loc % 8]).collect();
        let mut ht = 0;
        for (i, &st) in self.steps.iter().enumerate() {
            let (nodes, at) = if i < self.low { (&h, loc >> ht) } else { (&self.top[i - self.low], x >> ht) };
            for j in at >> st << st..((at >> st) + 1) << st {
                if j != at {
                    out.extend(pick(nodes, j))
                }
            }
            if i + 1 < self.low {
                h = parents(&h, st, self.how, (ht + st, (8 * base) >> (ht + st)))
            }
            ht += st;
        }
        out
    }
    /// The multi-opening of a binary tree with its root alone (aggregate-proof-system.md, section 7.3, step 5): the
    /// distinct rows of xs in ascending index, then the digests that those rows do not determine.
    pub fn open_multi(&self, xs: &[usize]) -> MultiOpening {
        assert!(
            self.capb == 0 && self.steps.iter().all(|&s| s == 1),
            "a multi-opening is of a binary tree with its root only"
        );
        let mut ds: Vec<usize> = xs.to_vec();
        ds.sort_unstable();
        ds.dedup();
        let paths = self.open(&ds);
        let wd = self.wd;
        let rows: Vec<Vec<u64>> = paths.iter().map(|p| p[..wd].to_vec()).collect();
        let mut hints = Vec::new();
        // Known nodes at the current height, ascending, each with the index of a path through it.
        let mut known: Vec<(usize, usize)> = ds.iter().enumerate().map(|(q, &x)| (x, q)).collect();
        for h in 0..self.steps.len() {
            let mut i = 0;
            while i < known.len() {
                let (a, q) = known[i];
                if i + 1 < known.len() && known[i + 1].0 == a ^ 1 {
                    i += 2;
                    continue;
                }
                let o = wd + h * HW;
                hints.push(crate::outer::arr::from_fn(|w| paths[q][o + w]));
                i += 1;
            }
            known = known.iter().map(|&(a, q)| (a >> 1, q)).collect();
            known.dedup_by_key(|k| k.0);
        }
        MultiOpening { rows, hints }
    }
}
/// A multi-opening of one level: distinct rows in ascending index, then the digests that they do not determine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiOpening {
    /// The distinct rows.
    pub rows: Vec<Vec<u64>>,
    /// The digests that the rows do not determine, in the order of the climb.
    pub hints: Vec<Digest>,
}
impl MultiOpening {
    /// The words of the opening, with the first hw words of each digest.
    pub fn words_cut(&self, hw: usize) -> Vec<u64> {
        self.rows.iter().flatten().chain(self.hints.iter().flat_map(|d| &d[..hw])).copied().collect()
    }
}
/// The value alone. A test may also hold a step of the encoder back here.
#[cfg(not(test))]
macro_rules! arrived {
    ($value:expr, $step:expr, $reads:expr) => {
        $value
    };
}
#[cfg(test)]
macro_rules! arrived {
    ($value:expr, $step:expr, $reads:expr) => {
        ($value, $crate::outer::merkle::tests::arrived($step, $reads)).0
    };
}
mod bit_maps;
mod planes;

#[cfg(test)]
mod tests {
    use super::*;
    use aggregate_hash::{One, Strings, keyed_start};
    use core::cell::Cell;
    use core::sync::atomic::{AtomicBool, Ordering::SeqCst};
    use std::time::{Duration, Instant};

    thread_local!(static HOLDS: Cell<Option<usize>> = const { Cell::new(None) });
    static CAME: AtomicBool = AtomicBool::new(false);

    /// Steps from number "reads" on read a coset. On threads that hold k, step k reads waits until a step from
    /// (k + 1) reads on has come, and then 300 ms more.
    pub(super) fn arrived(step: usize, reads: usize) {
        let Some(k) = HOLDS.get() else { return };
        if step >= (k + 1) * reads {
            CAME.store(true, SeqCst)
        } else if step == k * reads {
            let start = Instant::now();
            while !CAME.load(SeqCst) {
                assert!(start.elapsed() < Duration::from_secs(600), "no later step came");
                std::thread::yield_now()
            }
            std::thread::sleep(Duration::from_millis(300))
        }
    }
    /// A step that reads a coset waits for a late step that writes it. On eight cosets, which share four places in
    /// memory, a step that writes a place again waits for a late step that reads it.
    #[test]
    fn steps_wait_for_late_writers_and_late_readers() {
        let start = keyed_start(&One, Strings::Outer.tree(), &[5; 8]);
        let tree = KeyedTree { number: 17, digest_words: 4, start };
        for (k, rate) in [(0, 1), (1, 3)] {
            // No other run takes these words, so pooled memory cannot hold the right values from an earlier one.
            let src = |c: usize, b: usize| {
                K8::splat(((k << 48 | c << 32 | b) as u64 + 3).wrapping_mul(0x2545_f491_4f6c_dd1d))
            };
            let plain = Tree::by_columns(13, rate, 130, 0, How::Keyed(tree), src);
            let pool =
                rayon::ThreadPoolBuilder::new().num_threads(4).start_handler(move |_| HOLDS.set(Some(k)));
            CAME.store(false, SeqCst);
            let fast = pool.build().unwrap().install(|| planes::commit(13, rate, 130, tree, src));
            assert!(CAME.load(SeqCst) && fast.root() == plain.root(), "rate {rate}")
        }
    }

    /// The transform over bit planes and the one over columns give one tree, on any number of threads.
    #[test]
    fn planes_and_columns_give_one_tree() {
        for (n, rate, wd, words, want) in [
            (3, 1, 1, 4, 0x57629d95875cb233),
            (5, 2, 9, 6, 0x2db3ba0b3fee0daa),
            (9, 3, 63, 4, 0x577022840bfc9f7e),
            (12, 2, 17, 4, 0xca3b9bc70651e680),
            (13, 1, 130, 4, 0x67d479f2812114ae),
        ] {
            if words > HW {
                continue;
            }
            let start = keyed_start(&One, Strings::Outer.tree(), &[5; 8]);
            let tree = KeyedTree { number: 17, digest_words: words, start };
            let src = |c: usize, b: usize| {
                K8::from_array(core::array::from_fn(|l| {
                    ((c << 40 | b << 3 | l) as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29)
                }))
            };
            let plain = Tree::by_columns(n, rate, wd, 0, How::Keyed(tree), src);
            let at = [0, 1, 5, (1 << (n + rate)) - 1];
            for threads in [1, 3, 8] {
                let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
                let fast = pool.install(|| planes::commit(n, rate, wd, tree, src));
                assert!(fast.root() == plain.root() && fast.open(&at) == plain.open(&at), "{n} {threads}");
                assert_eq!(fast.open_multi(&at).words_cut(words), plain.open_multi(&at).words_cut(words))
            }
            assert_eq!(plain.root()[0], want)
        }
    }
}
