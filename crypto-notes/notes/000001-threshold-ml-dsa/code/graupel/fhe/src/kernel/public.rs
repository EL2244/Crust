//! The portable forms of the calls that serve the evaluation of public ciphertexts. They are written to be
//! read, and tests hold the wide kernel equal to them.
use super::*;

/// This kernel's extend always makes the whole transform.
fn words(term: Term<'_>) -> &[u32] {
    let (Term::Slots(words) | Term::Extended(words)) = term;
    words
}

/// The words that one pass sums at a time.
const BLOCK: usize = 16;

/// Signed sums of products of words, and their reduction.
struct Sums {
    p: u64,
    inverse: u32,
    /// 2^32 modulo p, and the multiple of p in (2^63 - p, 2^63].
    r: u64,
    gain: u64,
}

impl Sums {
    fn new(p: u64) -> Self {
        Self { p, inverse: inverse_word(p as u32), r: (1 << 32) % p, gain: (1 << 63) / p * p }
    }

    /// sums += a b, on signed words. The callers keep each sum below 2^63 - p in size.
    #[inline(always)]
    fn add(sums: &mut [i64; BLOCK], a: &[u32; BLOCK], b: &[u32; BLOCK]) {
        for t in 0..BLOCK {
            sums[t] = sums[t].wrapping_add(a[t] as i32 as i64 * b[t] as i32 as i64);
        }
    }

    /// The sums over R, as residues. A sum gains a multiple of p, folds to below 2^32 (p + 1), and loses the
    /// multiple of p that clears its low half.
    #[inline(always)]
    fn over_r(&self, sums: [i64; BLOCK]) -> [u32; BLOCK] {
        let (p, mut out) = (self.p as u32, [0; BLOCK]);
        for t in 0..BLOCK {
            let x = (sums[t] as u64).wrapping_add(self.gain);
            let x = (x & 0xffff_ffff).wrapping_add((x >> 32).wrapping_mul(self.r));
            let clearing = ((x as u32).wrapping_mul(self.inverse) as u64).wrapping_mul(self.p);
            let y = ((x >> 32) as u32).wrapping_sub((clearing >> 32) as u32).wrapping_add(p);
            let y = y.min(y.wrapping_sub(p));
            out[t] = y.min(y.wrapping_sub(p));
        }
        out
    }
}

/// Block i of a list of words.
#[inline(always)]
fn block(words: &[u32], i: usize) -> &[u32; BLOCK] {
    &words.as_chunks().0[i]
}

impl Portable {
    /// Eight products of a residue and a centred scalar stay below 2^62.
    pub fn lincomb(&self, out: &mut [u32], a: &[&[u32]], k: &[u64]) {
        let (p, sums) = (self.p(), Sums::new(self.p()));
        let k = Vec::from_iter(k.iter().map(|&k| [centred(mulm(k % p, self.r(), p), p); BLOCK]));
        for (i, out) in out.as_chunks_mut::<BLOCK>().0.iter_mut().enumerate() {
            out.fill(0);
            for (a, k) in a.chunks(8).zip(k.chunks(8)) {
                let mut run = [0; BLOCK];
                a.iter().zip(k).for_each(|(a, k)| Sums::add(&mut run, block(a, i), k));
                self.add(out, &sums.over_r(run));
            }
        }
    }

    pub fn dot2(&self, o0: &mut [u32], o1: &mut [u32], d: &[&[u32]], k0: &[&[u32]], k1: &[&[u32]]) {
        for (out, k) in [(o0, k0), (o1, k1)] {
            out.fill(0);
            d.iter().zip(k).for_each(|(d, k)| self.mac(out, d, k));
        }
    }

    /// Sixteen products of centred words stay below 2^62.
    pub fn line_products(&self, out: &mut [[Line; 16]], d: &[[Line; 8]], k: &[[Line; 2]]) {
        let sums = Sums::new(self.p());
        for (out, k) in out.iter_mut().zip(k.chunks(d.len())) {
            for (at, out) in out.iter_mut().enumerate() {
                out.fill(0);
                for (d, k) in d.chunks(16).zip(k.chunks(16)) {
                    let mut run = [0; BLOCK];
                    d.iter().zip(k).for_each(|(d, k)| Sums::add(&mut run, &d[at / 2], &k[at % 2]));
                    self.add(out, &sums.over_r(run));
                }
            }
        }
    }

    pub fn permute(&self, out: &mut [u32], a: &[u32], map: Map) {
        for (out, &r) in out.as_chunks_mut::<ROW>().0.iter_mut().zip(map.rows) {
            let source = &a[r as usize * ROW..][..ROW];
            out.iter_mut().zip(map.in_row).for_each(|(x, &i)| *x = source[i as usize]);
        }
    }

    pub fn extend(&self, out: &mut [u32], extension: &Extension, digit: &[&[u32]], _whole: bool) {
        let (sums, factors) =
            (Sums::new(self.p()), Vec::from_iter(extension.factors.iter().map(|&k| [k; BLOCK])));
        for (i, out) in out.as_chunks_mut().0.iter_mut().enumerate() {
            let mut sum = [0; BLOCK];
            digit.iter().zip(&factors).for_each(|(y, k)| Sums::add(&mut sum, block(y, i), k));
            *out = sums.over_r(sum);
        }
        self.ntt(out);
    }

    pub fn accumulate(
        &self,
        out: [&mut [u32]; 2],
        keep: [Option<u64>; 2],
        keyed: &[Keyed],
        scale: u64,
        scaled: [Option<Scaled>; 2],
    ) {
        for (s, out) in out.into_iter().enumerate() {
            let (sums, mut products) = (Sums::new(self.p()), vec![0; out.len()]);
            for (i, out) in products.as_chunks_mut().0.iter_mut().enumerate() {
                let mut sum = [0; BLOCK];
                keyed.iter().for_each(|(d, key)| Sums::add(&mut sum, block(words(*d), i), block(key[s], i)));
                *out = sums.over_r(sum);
            }
            let (old, (term, k)) = (out.to_vec(), scaled[s].unwrap_or((Term::Slots(&products), 0)));
            // With no scalar to keep them, the present words of out need not be residues.
            let old = if keep[s].is_some() { &old } else { &products };
            self.lincomb(out, &[&products, old, words(term)], &[scale, keep[s].unwrap_or(0), k]);
        }
    }

    pub fn tensor(
        &self,
        low: Option<[&mut [u32]; 2]>,
        top: &mut [u32],
        x: [&[&[u32]]; 2],
        y: [&[&[u32]]; 2],
        rest: Option<[&[u32]; 2]>,
        k: u64,
    ) {
        let mut cross = vec![0; top.len()];
        self.dot2(&mut cross, top, x[1], y[0], y[1]);
        self.smul(top, k);
        let Some([o0, o1]) = low else { return };
        self.dot2(o0, o1, x[0], y[0], y[1]);
        self.add(o1, &cross);
        for (s, out) in [o0, o1].into_iter().enumerate() {
            self.smul(out, k);
            rest.iter().for_each(|rest| self.add(out, rest[s]));
        }
    }

    pub fn leaf_products(
        &self,
        out: &mut [[&mut [u32]; 3]],
        b: [&[&[u32]]; 2],
        g: [&[&[u32]]; 2],
        k: &[u64],
    ) {
        let (words, n, m) = (out[0][0].len(), b[0].len(), g[0].len());
        for ([t0, t1, t2], k) in out.iter_mut().zip(k.chunks_exact((m + 1) * (n + 1))) {
            let leaf = |s: usize, k: &[u64]| {
                let mut leaf = vec![0; words];
                self.lincomb(&mut leaf, b[s], &k[..n]);
                self.add(&mut leaf, &vec![if s == 0 { (k[n] % self.p()) as u32 } else { 0 }; words]);
                leaf
            };
            let leaves = [0, 1].map(|s| Vec::from_iter(k.chunks_exact(n + 1).map(|k| leaf(s, k))));
            let [low, high] = leaves.each_ref().map(|half| Vec::from_iter(half.iter().map(|x| &x[..])));
            let mut cross = vec![0; words];
            self.dot2(t0, t1, &low[..m], g[0], g[1]);
            self.dot2(&mut cross, t2, &high[..m], g[0], g[1]);
            self.add(t0, low[m]);
            self.add(t1, &cross);
            self.add(t1, high[m]);
        }
    }
}
