//! The circuit sl: the glue between the copies of the region, row for row as in Lean's GlueText, and its witness.
use crate::fips205::{self as slh, CHAINS, CONTEXT, IV, LAYERS, TREES};
use crate::region::*;
use crate::route::{network, plan, settings, FIXED};
use ledger::{bytes, W};
use prover::cx::{Cx, Dv, Fv, In, Kv, Mode, Part, Row};
use prover::node::{Frames, Object, Ports};

pub const ID: u64 = 14;
/// Numbers of auxiliary words: bits, the tree, addresses, switches.
const BITS: [usize; 6] = [0, 128, 384, 640, 896, 1216];
const ADDRESS: usize = 1217;
const SWITCH: usize = 1283;

#[derive(Clone, Copy)]
enum Bit {
    At(u32),
    Is(bool),
}
fn constant(n: usize, v: u64) -> Vec<Bit> {
    (0..n).rev().map(|i| Bit::Is(i < 64 && v >> i & 1 == 1)).collect()
}
fn text(b: &[u8]) -> Vec<Bit> {
    b.iter().flat_map(|x| constant(8, *x as u64)).collect()
}
fn padded(n: usize, b: &[Bit]) -> Vec<Bit> {
    [&constant(n - b.len(), 0), b].concat()
}
type Item = [Kv; 3];
/// What a cheating prover changes while it fills the table. Only tests use it.
#[derive(Clone, Copy)]
pub enum Lie {
    None,
    /// the key and message that the output names
    Shown(W, W),
    /// what the verification computed
    Trace(fn(&mut slh::Trace)),
    /// the longest chain takes the shortest slot, and starts where the slot starts
    Slot,
    /// the first switch hands on its first chain twice
    Twice,
}

pub struct Leaf {
    pub sha: Sha,
    aux: Vec<u32>,
    /// (place, word) of the region, by place
    placed: Vec<(u32, u32)>,
    switches: Vec<(usize, usize)>,
    /// the place in the list of items that each slot reads
    order: Vec<usize>,
    plan: Vec<Vec<(usize, usize)>>,
    /// the chaining value of the hash of key and message
    tag: W,
}
/// Whether a chain goes through the network.
fn routed(i: &usize) -> bool {
    i % CHAINS != 32
}
impl Leaf {
    pub fn new(tag: W) -> Leaf {
        let (sha, mut switches) = (Sha::new(), vec![]);
        let out = network(&(0..CHAINS * LAYERS).filter(routed).collect::<Vec<_>>(), &mut switches);
        let order = (0..CHAINS * LAYERS).filter(|i| !routed(i)).chain(out).collect();
        let free = (0..COPIES).flat_map(|q| sha.region.unused.iter().map(move |p| (q << 17) as u32 + p));
        let aux: Vec<u32> = free.take(SWITCH + 6 * switches.len()).collect();
        assert_eq!(aux.len(), SWITCH + 6 * switches.len());
        let mut placed: Vec<(u32, u32)> = sha.region.pos.iter().copied().zip(0..).collect();
        placed.sort();
        Leaf { sha, aux, placed, switches, order, plan: plan(COPIES), tag }
    }
    fn col(&self, q: usize, i: usize) -> u32 {
        (q << 17) as u32 + self.sha.region.pos[self.sha.io[i] as usize]
    }
    fn room(&self, pair: usize) -> usize {
        self.plan[pair].iter().map(|r| self.sha.runs[r.1].1).sum()
    }
    /// The advice for Lean's check: places, runs, the words that rows set, auxiliary words, switches, order and plan.
    pub fn advice(&self) -> Vec<u64> {
        let place = |w: &u32| self.sha.region.pos[*w as usize] as usize;
        let pairs = |v: &[(usize, usize)]| v.iter().flat_map(|p| [p.0, p.1]).collect();
        let mut lists: Vec<Vec<usize>> = vec![self.sha.io.iter().map(place).collect(), pairs(&self.sha.runs)];
        lists.extend([self.sha.sets.iter().map(place).collect(), self.aux.iter().map(|x| *x as usize).collect()]);
        lists.extend([pairs(&self.switches), self.order.clone()]);
        lists.extend(self.plan.iter().map(|r| r.iter().flat_map(|&(q, k)| [q, self.sha.runs[k].0, self.sha.runs[k].1]).collect()));
        let words = lists.iter().flat_map(|l| [l.len()].into_iter().chain(l.iter().copied()));
        [lists.len()].into_iter().chain(words).map(|x| x as u64).collect()
    }

    /// Writes the region and the auxiliary words. Fails if the signature does not fit the staircase.
    fn fill(&self, c: &mut Cx, vk: &W, m: &W, sig: &[u64], lie: Lie) -> Option<()> {
        let mut w = vec![[0u64; 32]; self.sha.region.io.len()];
        w[0] = [!0; 32];
        let (io, mut n) = (&self.sha.io, 0);
        let mut t = slh::verify(vk, m, sig, &mut |h, b, _| {
            h.iter().chain(b).enumerate().for_each(|(i, x)| w[io[CALLS + 17 * (n % 22) + i] as usize][n / 22] = *x);
            n += 1;
        });
        let shown = if let Lie::Shown(a, b) = lie { [a, b] } else { [*vk, *m] };
        if let Lie::Trace(f) = lie {
            f(&mut t);
        }
        let bits = [slh::be(&sig[..2]), bytes(&shown), slh::be(&t.digest.inner), slh::be(&t.digest.words)].concat();
        (0..BITS[5]).for_each(|i| c.set(self.aux[i], (bits[i / 8] >> (7 - i % 8) & 1) as u64));
        c.set(self.aux[BITS[5]], t.digest.tree);
        for (i, x) in t.seeded.iter().chain([&t.digest.tree]).enumerate() {
            w[io[SEED + i] as usize] = [*x; 32];
        }
        for (j, x) in t.signed.iter().enumerate() {
            (0..2).for_each(|i| w[io[SIGNED + i] as usize][j] = x[i]);
            let (_, tree, leaf) = t.chains[CHAINS * j].at;
            let a = slh::address((j, tree, 0, 0, 0, 0));
            (0..3).for_each(|k| c.set(self.aux[ADDRESS + 3 * j + k], [a[0], a[1], leaf][k]));
        }
        // the longest chains go to the longest slots
        let mut sorted: Vec<usize> = (0..t.chains.len()).filter(routed).collect();
        let inputs = sorted.clone();
        sorted.sort_by_key(|&i| t.chains[i].digit);
        if let Lie::Slot = lie {
            sorted.swap(0, inputs.len() - 1);
        }
        let (mut to, mut swaps) = (vec![0; t.chains.len()], vec![]);
        sorted.iter().enumerate().for_each(|(k, &i)| to[i] = k);
        settings(&inputs.iter().map(|&i| to[i]).collect::<Vec<_>>(), &mut swaps);
        let name = |x: &slh::Chain| (x.digit | x.index << 4 | x.at.0 << 10) as u64 | x.at.2 << 15;
        let mut at: Vec<usize> = (0..t.chains.len()).collect();
        for (k, (&(a, b), swap)) in self.switches.iter().zip(swaps).enumerate() {
            if swap {
                at.swap(a, b);
            }
            if k == 0 && matches!(lie, Lie::Twice) {
                let short = if t.chains[at[a]].digit < t.chains[at[b]].digit { at[b] } else { at[a] };
                (at[a], at[b]) = (short, short);
            }
            for (i, x) in [a, b].map(|p| &t.chains[at[p]]).into_iter().enumerate() {
                (0..3).for_each(|j| c.set(self.aux[SWITCH + 6 * k + 3 * i + j], [x.end[0], x.end[1], name(x)][j]));
            }
        }
        let pair = |p: usize, i: usize| (io[PAIRS + 21 * (p % 16) + i] as usize, p / 16);
        let chains = |p: usize| [0, 1].map(|l| &t.chains[at[self.order[2 * p + l]]]);
        for p in 0..self.plan.len() {
            let (x, s) = (chains(p), 15 - self.room(p));
            if x.iter().any(|x| x.digit < s) && !matches!(lie, Lie::Slot) {
                return None;
            }
            for (i, v) in [name(x[0]), name(x[1]), bound(s)].into_iter().enumerate() {
                w[pair(p, i).0][pair(p, i).1] = v;
            }
        }
        self.sha.run(&mut w, false);
        for (p, runs) in self.plan.iter().enumerate() {
            let (x, mut s, q0) = (chains(p), 15 - self.room(p), p / 16);
            let mut v = x.map(|x| (x.digit..s).fold(x.start, |v, k| slh::step(&t.seeded, x.at, x.index, k, &v)));
            for &(q, k) in runs {
                let (a, n) = self.sha.runs[k];
                (0..17).for_each(|i| w[io[a + i] as usize][q] = w[pair(p, 3 + i).0][q0]);
                (0..4).for_each(|i| w[io[a + 17 + i] as usize][q] = v[i / 2][i % 2]);
                for j in 0..n {
                    w[io[a + 21 + 5 * j] as usize][q] = w[pair(p, 20).0][q0] << (24 - s) ^ s as u64;
                    for l in (0..2).filter(|&l| x[l].digit <= s) {
                        v[l] = slh::step(&t.seeded, x[l].at, x[l].index, s, &v[l]);
                    }
                    s += 1;
                }
            }
        }
        self.sha.run(&mut w, true);
        for block in self.placed.chunk_by(|a, b| a.0 >> 8 == b.0 >> 8) {
            (0..COPIES).for_each(|q| block.iter().for_each(|&(p, i)| c.set((q << 17) as u32 + p, w[i as usize][q])));
        }
        c.ok &= t.valid;
        Some(())
    }

    /// The frame, and in set-up mode the glue. The output is the ledger's hash of key and message.
    pub fn lay(&self, frames: &Frames, c: &mut Cx, key: &W, data: Option<(&W, &W, &[u64], Lie)>) -> Option<(Ports, Object)> {
        if let Some((vk, m, sig, lie)) = data {
            self.fill(c, vk, m, sig, lie)?;
        }
        let mut g = Glue { l: self, c, call: 0 };
        if g.c.mode == Mode::Setup {
            g.rows();
        }
        let b: Vec<Bit> = (BITS[1]..BITS[3]).map(|i| Bit::At(self.aux[i])).collect();
        let words = b.chunks(64).map(|x| g.msb(&x.rchunks(8).flatten().copied().collect::<Vec<_>>()));
        let x: Vec<Kv> = g.c.cd(&self.tag).into_iter().chain(words.collect::<Vec<_>>()).collect();
        c.resume(1023);
        let lf = c.ck(64 | 10 << 32);
        let root = c.compress(&Kv::default(), &lf, &std::array::from_fn(|i| In::Wire(&x[i])), None).1;
        c.free_words((193..208).map(|j| 256 * 1024 + j).collect());
        Some(frames.flat_leaf(c, ID, key, &root, 511))
    }
}
/// The bit that a pair's thresholds must avoid, if its steps start at s.
fn bound(s: usize) -> u64 {
    0x10001 << s >> 1 & 0x7fff7fff
}

struct Glue<'a> {
    l: &'a Leaf,
    c: &'a mut Cx,
    call: usize,
}
impl Glue<'_> {
    fn aux(&self, i: usize) -> Kv {
        self.c.at(self.l.aux[i])
    }
    fn col(&self, q: usize, i: usize) -> Kv {
        self.c.at(self.l.col(q, i))
    }
    fn msb(&self, b: &[Bit]) -> Kv {
        let term = |(i, b): (usize, &Bit)| match *b {
            Bit::At(x) => self.c.at(x).scale(1 << i),
            Bit::Is(x) => self.c.ck((x as u64) << i),
        };
        b.iter().rev().enumerate().map(term).fold(Kv::default(), |s, x| s.xor(&x))
    }
    fn eq(&mut self, a: &Kv, b: &Kv) {
        self.c.eqk(a, b);
    }
    fn mul(&mut self, a: &[Kv], b: &[Kv], c: &[Kv]) {
        let f = |x: &[Kv]| Fv::pack(&[0, 1, 2].map(|i| x.get(i).cloned().unwrap_or_default())).form();
        self.c.push_row(Part::Main, false, Row { ps: vec![(f(a), f(b))], c: f(c) });
    }
    fn bits(&mut self, o: usize, n: usize) -> Vec<Bit> {
        for t in (o..o + n).collect::<Vec<_>>().chunks(3) {
            let [a, b, c] = [0, 1, 2].map(|i| t.get(i).map_or(Kv::default(), |x| self.aux(*x)));
            let (z, y) = ([a.clone(), b.clone(), c.clone()], b.xor(&c));
            self.mul(&z, &z, &[a, c, y]);
        }
        (o..o + n).map(|i| Bit::At(self.l.aux[i])).collect()
    }
    fn split(&mut self, o: usize, v: &[Kv]) -> Vec<Bit> {
        let b = self.bits(o, 64 * v.len());
        v.iter().zip(b.chunks(64)).for_each(|(v, x)| self.eq(v, &self.msb(x)));
        b
    }
    /// Calls on 8 n + 1 words, some of them free. Returns the words and the last state.
    fn hash(&mut self, mut s: Dv, mut x: Vec<Option<Kv>>) -> (Vec<Kv>, Dv) {
        for i in (0..x.len() - 1).step_by(8) {
            let (q, p) = (self.call / 22, CALLS + 17 * (self.call % 22));
            self.call += 1;
            (0..4).for_each(|j| self.eq(&self.col(q, p + j), &s[j]));
            for j in 0..9 {
                let w = self.col(q, p + 4 + j);
                if let Some(a) = x[i + j].replace(w.clone()) {
                    self.eq(&w, &a);
                }
            }
            s = [0, 1, 2, 3].map(|j| self.col(q, p + 13 + j));
        }
        (x.into_iter().flatten().collect(), s)
    }
    fn sha(&mut self, s: &Dv, b: &[&[Bit]]) -> Dv {
        let b = [&constant(16, 0), &b.concat()[..], &constant(48, 0)].concat();
        self.hash(s.clone(), b.chunks(64).map(|x| Some(self.msb(x))).collect()).1
    }
    fn th(&mut self, h: &Dv, v: [Kv; 3], x: Vec<Option<Kv>>) -> (Vec<Kv>, [Kv; 2]) {
        let (k, tail): (_, Vec<_>) = (x.len(), slh::tail(x.len()).iter().map(|w| Some(self.c.ck(*w))).collect());
        let (w, s) = self.hash(h.clone(), v.map(Some).into_iter().chain(x).chain(tail).collect());
        (w[3..3 + k].to_vec(), [s[0].clone(), s[1].clone()])
    }
    /// The first two words of the address in layer j, of this type.
    fn address(&mut self, j: usize, ty: u64, tree: &[Bit], leaf: &[Bit]) -> [Kv; 2] {
        let (t, a) = (padded(64, tree), [0, 1, 2].map(|k| self.aux(ADDRESS + 3 * j + k)));
        self.eq(&a[0], &self.msb(&[&constant(8, j as u64), &t[..40]].concat()));
        self.eq(&a[1], &self.msb(&[&t[40..], &constant(40, 0)].concat()));
        self.eq(&a[2], &self.msb(leaf));
        let e = a[1].xor(&self.c.ck(ty << 32));
        [a[0].clone(), if ty == 2 { e } else { e.xor(&a[2]) }]
    }
    fn third(&self, z: u64, i: &[Bit]) -> Kv {
        self.msb(i).xor(&self.c.ck(z << 32))
    }
    /// n levels; the index has its highest bit first
    fn climb(&mut self, h: &Dv, v: &[Kv; 2], n: usize, index: &[Bit], mut x: [Kv; 2]) -> [Kv; 2] {
        for z in 0..n {
            let (rest, t) = (&index[..index.len() - 1 - z], self.msb(&index[index.len() - 1 - z..][..1]));
            let (w, y) = self.th(h, [v[0].clone(), v[1].clone(), self.third(z as u64 + 1, rest)], vec![None; 4]);
            self.mul(&[t], &[w[0].xor(&w[2]), w[1].xor(&w[3])], &[x[0].xor(&w[0]), x[1].xor(&w[1])]);
            x = y;
        }
        x
    }
    fn rows(&mut self) {
        let (l, iv) = (self.l, self.c.cd(&IV));
        (0..COPIES).for_each(|q| self.eq(&self.col(q, 0), &self.c.ck(!0)));
        let [r, pk, y] = [0, 1, 2].map(|i| self.bits(BITS[i], BITS[i + 1] - BITS[i]));
        let h = self.sha(&iv, &[&pk[..128], &constant(384, 0)]);
        let context = text(&[&[0, CONTEXT.len() as u8], CONTEXT].concat());
        let t = self.sha(&iv, &[&r, &pk, &context, &y, &text(&slh::pad(82 + CONTEXT.len()))]);
        let t = self.split(BITS[3], &t);
        let t = self.sha(&iv, &[&r, &pk[..128], &t]);
        let [a, b] = [0, 1].map(|i| self.sha(&t, &[&constant(32, i), &text(&slh::pad(68))]));
        let d = self.split(BITS[4], &[&a[..], &b[..1]].concat());
        let (mut tree, mut leaf, all) = (&d[201..264], &d[269..272], self.aux(BITS[5]));
        self.eq(&all, &self.msb(tree));
        for q in 0..COPIES {
            h.iter().chain([&all]).enumerate().for_each(|(i, x)| self.eq(&self.col(q, SEED + i), x));
        }
        let (v, mut roots) = (self.address(0, 3, tree, leaf), vec![]);
        for i in 0..TREES {
            let b = [&constant(6, i as u64), &d[6 * i..6 * i + 6]].concat();
            let x = self.th(&h, [v[0].clone(), v[1].clone(), self.third(0, &b)], vec![None; 2]).1;
            roots.extend(self.climb(&h, &v, 6, &b, x).map(Some));
        }
        let [a, e] = self.address(0, 4, tree, leaf);
        let (mut x, mut items): (_, Vec<Item>) = (self.th(&h, [a, e, Kv::default()], roots).1, vec![]);
        for j in 0..LAYERS {
            (0..2).for_each(|i| self.eq(&self.col(j, SIGNED + i), &x[i]));
            let [a, e] = self.address(j, 1, tree, leaf);
            let (w, y) = self.th(&h, [a, e, Kv::default()], vec![None; 2 * CHAINS]);
            for (i, p) in w.chunks(2).enumerate() {
                let name = self.col(j, SIGNED + 2 + i).xor(&self.c.ck((16 * i + 1024 * j) as u64));
                items.push([p[0].clone(), p[1].clone(), name.xor(&self.aux(ADDRESS + 3 * j + 2).scale(1 << 15))]);
            }
            let v = self.address(j, 2, tree, leaf);
            x = self.climb(&h, &v, 3, leaf, y);
            (tree, leaf) = tree.split_at(tree.len().saturating_sub(3));
        }
        x.iter().zip(pk[128..].chunks(64)).for_each(|(x, b)| self.eq(x, &self.msb(b)));
        let sum = |a: &Item, b: &Item| [0, 1, 2].map(|i| a[i].xor(&b[i]));
        for (k, &(a, b)) in l.switches.iter().enumerate() {
            let [p, q] = [0, 3].map(|o| [0, 1, 2].map(|i| self.aux(SWITCH + 6 * k + o + i)));
            self.mul(&sum(&items[a], &p), &sum(&items[b], &p), &[]);
            sum(&items[a], &items[b]).iter().zip(&sum(&p, &q)).for_each(|(x, y)| self.eq(x, y));
            (items[a], items[b]) = (p, q);
        }
        for (p, runs) in l.plan.iter().enumerate() {
            let (q0, at, mut s) = (p / 16, PAIRS + 21 * (p % 16), 15 - l.room(p));
            let [a, b] = [0, 1].map(|i| &items[l.order[2 * p + i]]);
            [&a[2], &b[2], &self.c.ck(bound(s))].into_iter().enumerate().for_each(|(i, x)| self.eq(&self.col(q0, at + i), x));
            let mut last: Option<Dv> = None;
            for &(q, k) in runs {
                let (r, n) = l.sha.runs[k];
                (0..17).for_each(|i| self.eq(&self.col(q, r + i), &self.col(q0, at + 3 + i)));
                last.iter().flatten().enumerate().for_each(|(i, x)| self.eq(&self.col(q, r + 17 + i), x));
                for j in 0..n {
                    let control = self.col(q0, at + 20).scale(1 << (24 - s)).xor(&self.c.ck(s as u64));
                    self.eq(&self.col(q, r + 21 + 5 * j), &control);
                    s += 1;
                }
                last = Some([0, 1, 2, 3].map(|i| self.col(q, r + 17 + 5 * n + i)));
            }
            last.unwrap().iter().zip([&a[0], &a[1], &b[0], &b[1]]).for_each(|(y, x)| self.eq(y, x));
        }
        assert!(FIXED * 2 == LAYERS);
    }
}
