//! The fold O2 of the key table's rows, and the rounds on the key table (aggregate-inner-proof.md, section 5,
//! checks 2 to 4).

use super::*;

/// The values of one key in O2.
const PER_KEY: usize = LO * DF;
/// The lines of sixteen values that hold one key's values.
pub(super) const KEY_LINES: usize = PER_KEY / 16;
/// O2 of one half, by keys and across them.
pub(super) struct Folded {
    /// f[key][l], key after key.
    pub(super) f: Buf<[u32; DF]>,
    /// The same values across keys: entry x of block b holds value x of keys 16 b to 16 b + 15.
    across: Buf<[Line; PER_KEY]>,
}
/// f[key][l] = sum_(c, h) wc[c] r^(64 h) R_key[c][64 h + l], with wc of check 2. Half 1's rows below NP are
/// zero and left out. A sum has 4 ALL_ROWS products below 2^46.
pub(super) fn fold_keys<const M: u32>(
    key_table: &dyn KeySource,
    half: usize,
    p: &Powers<M>,
    phi: F,
) -> Folded {
    let (wr, ph) = (&p.w, powers_g::<M>(phi, VALUES));
    let wc = |c: usize| {
        if c < K * L {
            ph[DIGITS + c % L] * wr[c / L]
        } else if c < K * L + K {
            ph[DIGITS + L] * wr[c - K * L]
        } else if c < NP {
            ph[VALUES - 1]
        } else {
            pair_weight(p, &ph, c - NP)
        }
    };
    let first = if half == 0 && !key_table.params().keyless { 0 } else { NP };
    let w: Vec<[Weight; HI]> = (first..ALL_ROWS).map(wc).map(|x| map(p.rhi(), |y| weight(x * y))).collect();
    let nk = 1usize << key_table.params().log_keys;
    let (mut f, mut across) = (Buf::<[u32; DF]>::pooled(nk * LO), Buf::<[Line; PER_KEY]>::pooled(nk / 16));
    f.par_chunks_mut(16 * LO).zip(&mut across[..]).enumerate().for_each(|(b, (f, across))| {
        let rows = |key: usize| -> Vec<_> {
            (first..ALL_ROWS).map(|c| quarters(key_table.row(key.min(nk - 1), half, c))).collect()
        };
        let mut next = rows(16 * b);
        for (i, f) in f.as_chunks_mut::<LO>().0.iter_mut().enumerate() {
            let rows = core::mem::replace(&mut next, rows(16 * b + i + 1));
            for p in 0..LO / 16 {
                let mut s = [[vz(); 2]; DF];
                for ((row, next), w) in rows.iter().zip(&next).zip(&w) {
                    for h in 0..HI {
                        // The passes ask for the next key's lines of this row in the order of memory.
                        prefetch(&next[p][h]);
                        weigh(&mut s, &row[h][p], &w[h])
                    }
                }
                for (f, x) in f[16 * p..].as_chunks_mut::<8>().0.iter_mut().zip(halves(&s)) {
                    let x = stored(canon::<M>(x));
                    for (l, f) in f.iter_mut().enumerate() {
                        *f = map(x.0, |c| c[l])
                    }
                }
            }
        }
        let f = key_lines(f);
        for (x, out) in across.as_chunks_mut::<16>().0.iter_mut().enumerate() {
            *out = transpose16(from_fn(|i| &f[i][x]))
        }
    });
    Folded { f, across }
}
/// O2's long columns one after another, with row k of half hf as row 2 k + hf. A column holds planes_each
/// planes.
pub(super) fn columns(c2: [&Folded; 2], planes_each: usize) -> Buf<u64> {
    let across = c2.map(|x| x.across.as_chunks::<4>().0);
    let words = 2 * across[0].len();
    let mut out = Buf::<u64>::pooled((24 * DF).next_multiple_of(planes_each) * LO * words);
    // Each plane has a run of words for each l.
    let mut runs: Vec<Vec<&mut [u64]>> = (0..LO).map(|_| Vec::with_capacity(24 * DF + 16)).collect();
    for (i, run) in out.chunks_exact_mut(words).enumerate() {
        runs[i % LO].push(run)
    }
    runs.par_iter_mut().enumerate().for_each(|(u, runs)| {
        let (live, rest) = runs.split_at_mut(24 * DF);
        rest.iter_mut().for_each(|run| run.fill(0));
        let mut by_word = vec![[0; 24]; words];
        for (v, runs) in live.as_chunks_mut::<24>().0.iter_mut().enumerate() {
            for (k, x) in by_word.iter_mut().enumerate() {
                let lines = from_fn(|i| &across[k % 2][k / 2][i][DF * u + v]);
                lines.iter().for_each(|x| prefetch((*x as *const Line).wrapping_add(8 * PER_KEY)));
                *x = planes(lines)
            }
            for (b, run) in runs.iter_mut().enumerate() {
                run.iter_mut().zip(&by_word).for_each(|(x, w)| *x = w[b])
            }
        }
    });
    out
}

/// Entry [x][k][l][t] is the sum over keys of w[k][key][t] times value 16 x + l of the key in O2, over the
/// integers. It has one product below 2^46 for each key.
pub(super) fn key_sums(f: &[[u32; DF]], w: &[&[Weight]]) -> Vec<Vec<[Weight; 16]>> {
    let f = key_lines(f);
    let line = |x: usize| {
        let mut s = vec![[[vz(); 2]; DF]; w.len()];
        // The lines of 32 keys stay in the cache for all sums.
        for first in (0..f.len()).step_by(32) {
            for (s, w) in s.iter_mut().zip(w) {
                let lines = f[first..first + 32].iter().map(|f| &f[x % KEY_LINES]);
                let lines = lines.inspect(|x| prefetch((*x as *const Line).wrapping_add(32 * KEY_LINES)));
                weigh_all(s, lines.zip(&w[first..]))
            }
        }
        s.iter().map(integers).collect()
    };
    (0..KEY_LINES).into_par_iter().map(line).collect()
}

/// The rounds on the key table in one half. They take sum_(l, k) f[k][l] tw[l][k], where tw[l][k] = sum_q
/// mq^(t-q) x_q^l y_q^k + r^l eh[k] with y_q = x_q^64. Each of the t + 1 terms is a factor in l times a
/// factor in k, so the rounds over l need only the sums of f against the factors in k, and tw is made once l
/// is bound.
pub(super) struct TableRounds<const M: u32> {
    /// y_q^k, query after query.
    y: Vec<Vec<Line>>,
    /// eh, by key.
    ehat: Vec<F8s>,
    /// Row (l, q) holds term q's factor in l and its sum over keys, and zeros for q above t. After
    /// turn_to_keys, row k holds tw and f at key k.
    pub(super) table: Table<M, 2>,
}
impl<const M: u32> TableRounds<M> {
    /// The table before the rounds over l: xq holds each query's point, mq the batching challenge, e the
    /// weights eq(xs, j) of the slots, offsets each slot with its offset, and r the powers of r.
    pub(super) fn new(
        c2: &Folded,
        xq: &[u32],
        mq: F,
        e: &[F],
        offsets: &[(usize, usize)],
        r: &[G<M>],
    ) -> Self {
        let (t, nk) = (xq.len(), c2.f.len() / LO);
        let y: Vec<Vec<Line>> =
            xq.par_iter().map(|x| power_lines::<M>(powm(*x, LO as u64, M), nk / 16)).collect();
        let mut ehat = vec![G::<M>::ZERO; nk];
        for &(j, k) in offsets {
            ehat[k] = g(e[j])
        }
        let n = t.div_ceil(DF) + 1;
        let power = |q: usize, k: usize| y.get(q).map_or(0, |y| y[k / 16].as_flattened()[k % 16] as u64);
        // A key's weights are its powers of the y_q, DF at a time, and then the coordinates of eh.
        let weights = |i: usize| {
            if i / nk + 1 < n { from_fn(|c| power(DF * (i / nk) + c, i % nk)) } else { weight(ehat[i % nk]) }
        };
        let w: Vec<Weight> = (0..nk * n).into_par_iter().with_min_len(256).map(weights).collect();
        let sums = key_sums(&c2.f, &w.chunks(nk).collect::<Vec<_>>());
        let mp = powers_g::<M>(mq, t + 1);
        let per = (t + 1).div_ceil(8);
        let mut table = Table::new(LO * per);
        table.groups_mut().par_chunks_mut(per).enumerate().for_each(|(u, rows)| {
            let sum = |k: usize, v: usize| &sums[(DF * u + v) / 16][k][(DF * u + v) % 16];
            let entry = |q: usize| {
                if q < t {
                    let s: [u64; DF] = from_fn(|v| sum(q / DF, v)[q % DF]);
                    [mp[t - q] * powm(xq[q], u as u64, M), G::from_ints(&s)]
                } else if q == t {
                    [r[u], (0..DF).map(|v| G::<M>::from_ints(sum(n - 1, v)).mul_x(v)).sum()]
                } else {
                    [G::ZERO; 2]
                }
            };
            for (b, row) in rows.iter_mut().enumerate() {
                let x: [[G<M>; 2]; 8] = from_fn(|l| entry(8 * b + l));
                *row = from_fn(|c| gathered(|l| x[l][c]))
            }
        });
        let ehat = ehat.as_chunks::<8>().0.iter().map(|x| gathered(|l| x[l])).collect();
        Self { y, ehat, table }
    }
    /// Once l is bound to rs, the table over keys: tw and f. A sum has at most 64 DF products below 2^46.
    pub(super) fn turn_to_keys(&mut self, c2: &Folded, rs: &[F]) {
        let factor = |q: usize| G::<M>(map(self.table.groups()[q / 8][0].0, |c| c[q % 8]));
        let by_query: Vec<Weight> = (0..self.y.len()).map(|q| weight(factor(q))).collect();
        let last = mat(factor(self.y.len()));
        let eq = elements(&eq_of::<M>(rs));
        let by_value: Vec<Weight> = (0..PER_KEY).map(|x| weight(g::<M>(eq[x / DF]).mul_x(x % DF))).collect();
        let mut table = Table::new(self.ehat.len());
        table.groups_mut().par_chunks_mut(2).enumerate().for_each(|(b, rows)| {
            let (mut tw, mut tf) = ([[vz(); 2]; DF], [[vz(); 2]; DF]);
            let y: Vec<&Line> = self.y.iter().map(|y| &y[b]).collect();
            weigh_all(&mut tw, y.into_iter().zip(&by_query));
            weigh_all(&mut tf, c2.across[b].iter().zip(&by_value));
            for (i, (mut tw, tf)) in halves(&tw).into_iter().zip(halves(&tf)).enumerate() {
                tw.add_mat(F8::load(&self.ehat[2 * b + i]), &last);
                rows[i] = [stored(canon::<M>(tw)), stored(canon::<M>(tf))]
            }
        });
        self.table = table
    }
    /// fs and us, once the keys are bound. A group of eight keys adds less than 2^52 to the sum of us, so
    /// 2^12 keys stay below 2^61.
    pub(super) fn ends(&self, ep: &[F8s]) -> [F; 2] {
        let mut u = F8::zero();
        for (a, b) in ep.iter().zip(&self.ehat) {
            u.add_prod(F8::load(a), F8::load(b))
        }
        [fv(self.table.first(1)), fv(total::<M>(u))]
    }
}
