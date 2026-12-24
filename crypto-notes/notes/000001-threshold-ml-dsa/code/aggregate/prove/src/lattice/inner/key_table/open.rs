//! The openings of the key table's rows at the ring check's queries (aggregate-inner-proof.md, sections 3 and
//! 5), over both primes. An opening computes afresh the rows of the 2^HB positions of its query's block,
//! hashes them up to the stored height of the tree, and reads the siblings above from the stored levels.

use super::super::ring_check::KCOLS;
use super::super::ring_check::lanes::*;
use super::transform::*;
use super::*;
use crate::boolean::arr::from_fn;
use crate::boolean::arr::map;

/// The rows in pieces of 64 values, each a key's share of one column.
fn pieces(rows: &[u32]) -> &[[Line; H / 16]] {
    rows.as_chunks().0.as_chunks().0.as_chunks().0
}
/// What the openings read of the queries in one half. The 64 positions of a query's block are x0 times the
/// roots of unity of order 64, so they share y = x0^64.
struct Points<const M: u32> {
    /// y^key, query by query.
    y: Vec<Vec<Line>>,
    /// The limbs of y^key in the order in which fold reads them: by chunk of keys, limb, group of queries and
    /// pair of keys, with zeros past a group's queries.
    limbs: Vec<[[u32; GROUP]; CHUNK]>,
    /// x0^s as Shoup factors, query by query.
    twists: Vec<[(u64, u64); H]>,
}
/// The most queries whose sums stay in registers side by side.
const GROUP: usize = 6;
/// The pairs of keys whose limbs stay in the cache for all groups.
const CHUNK: usize = 16;
/// The keys over which the three sums that widen needs stay below 2^32.
const RUN: usize = 256;
/// A vector for each line of a piece.
type Four = [V; H / 16];
/// The queries of group g, when t queries are cut into groups of nearly one size.
fn group(t: usize, g: usize) -> core::ops::Range<usize> {
    let groups = t.div_ceil(GROUP);
    g * t / groups..(g + 1) * t / groups
}
/// The limbs of two lines with values x = x0 + 2^12 x1 below 2^23: x0, x1 and x0 + x1. Each 32-bit lane holds
/// a's limb in its low half and b's in its high half.
#[inline(always)]
fn limbs(a: &Line, b: &Line) -> [V; 3] {
    let (a, b, low) = (whole(a), whole(b), _mm512_set1_epi32(0xffff));
    let join = |a: V, b: V| _mm512_ternarylogic_epi64::<0xca>(low, a, b);
    let x0 = _mm512_and_si512(join(a, _mm512_slli_epi32::<16>(b)), _mm512_set1_epi32(0x0fff_0fff));
    let x1 = join(_mm512_srli_epi32::<12>(a), _mm512_slli_epi32::<4>(b));
    [x0, x1, _mm512_add_epi16(x0, x1)]
}
impl<const M: u32> Points<M> {
    /// The points of the queries qs in half pi.
    fn new(p: &KeyTableParams, pi: usize, qs: &[(usize, usize)]) -> Self {
        let x0: Vec<u32> = qs.iter().map(|q| p.point_in(pi, q.0, q.1 & !(H - 1))).collect();
        let lines = |x: &u32| power_lines::<M>(powm(*x, H as u64, M), (1 << p.log_keys) / 16);
        let twists = x0.par_iter().map(|x| map(base_powers::<M, H>(*x), shoup_m::<M>)).collect();
        Self::with(x0.par_iter().map(lines).collect(), twists)
    }
    /// The points from the powers y and the twists.
    fn with(y: Vec<Vec<Line>>, twists: Vec<[(u64, u64); H]>) -> Self {
        let limb = |l: usize, x: u32| [x & 0xfff, x >> 12, (x & 0xfff) + (x >> 12)][l];
        let pairs: Vec<&[[u32; 2]]> =
            y.iter().map(|y| y.as_flattened().as_flattened().as_chunks().0).collect();
        let groups = y.len().div_ceil(GROUP);
        let tile = |x: usize| {
            let (first, l, y) =
                (x / (3 * groups) * CHUNK, x / groups % 3, &pairs[group(y.len(), x % groups)]);
            from_fn(|i| {
                from_fn(|q| y.get(q).map_or(0, |y| limb(l, y[first + i][0]) | limb(l, y[first + i][1]) << 16))
            })
        };
        let limbs = (0..pairs[0].len() / CHUNK * 3 * groups).into_par_iter().map(tile).collect();
        Self { y, limbs, twists }
    }
    /// out[q][u] = sum_key y_q^key piece(key)[u], the column's polynomial modulo X^64 - y_q. The pieces lie
    /// step apart, and their values are below 2^23. A product x y takes three products of 16-bit limbs: x0
    /// y0, x1 y1 and (x0 + x1) (y0 + y1), which less the other two is x0 y1 + x1 y0.
    fn fold(&self, pieces: &[[Line; H / 16]], step: usize, out: &mut [[u32; H]]) {
        let (t, keys, groups) = (out.len(), 16 * self.y[0].len(), out.len().div_ceil(GROUP));
        let mut sums = vec![[[[vz(); H / 16]; GROUP]; 3]; groups];
        let mut wide = vec![[[vz(); 2]; H / 16]; t];
        let mut x = [[[vz(); H / 16]; CHUNK]; 3];
        // Each tile of a chunk asks for this many of the next chunk's lines, so that all tiles together ask
        // for all.
        let share = (2 * CHUNK * H / 16).div_ceil(3 * groups);
        for (first, y) in (0..keys).step_by(2 * CHUNK).zip(self.limbs.chunks_exact(3 * groups)) {
            for i in 0..CHUNK {
                let (a, b) = (&pieces[(first + 2 * i) * step], &pieces[(first + 2 * i + 1) * step]);
                for p in 0..H / 16 {
                    [x[0][i][p], x[1][i][p], x[2][i][p]] = limbs(&a[p], &b[p])
                }
            }
            let next = pieces.as_ptr().wrapping_add((first + 2 * CHUNK) * step);
            let mut asked = 0;
            for (l, y) in y.chunks_exact(groups).enumerate() {
                for (g, (s, y)) in sums.iter_mut().zip(y).enumerate() {
                    let s = &mut s[l];
                    let ahead = |i: usize| {
                        let line = asked + i * share / CHUNK;
                        next.wrapping_add(line / 4 * step).cast::<Line>().wrapping_add(line % 4)
                    };
                    match group(t, g).len() {
                        ..=4 => tile::<4>(s, &x[l], y, ahead),
                        5 => tile::<5>(s, &x[l], y, ahead),
                        _ => tile::<GROUP>(s, &x[l], y, ahead),
                    }
                    asked += share
                }
            }
            if (first + 2 * CHUNK).is_multiple_of(RUN.min(keys)) {
                for (g, s) in sums.iter_mut().enumerate() {
                    for (q, wide) in wide[group(t, g)].iter_mut().enumerate() {
                        (0..H / 16).for_each(|p| widen::<M>(&mut wide[p], from_fn(|l| s[l][q][p])))
                    }
                    *s = [[[vz(); H / 16]; GROUP]; 3]
                }
            }
        }
        for (out, wide) in out.iter_mut().zip(wide) {
            for (out, x) in out.as_chunks_mut().0.as_chunks_mut::<2>().0.iter_mut().zip(wide) {
                let [even, odd] = map(x, |x| csubm::<M>(red64m::<M>(x)));
                *out = line(_mm512_or_si512(even, _mm512_slli_epi64::<32>(odd)))
            }
        }
    }
    /// The power column x^e modulo X^64 - y_q, query by query.
    fn power(&self, e: usize, out: &mut [[u32; H]]) {
        for (out, y) in out.iter_mut().zip(&self.y) {
            *out = [0; H];
            out[e % H] = y.as_flattened().as_flattened()[e / H]
        }
    }
    /// The values of eight columns at the 64 positions of query q's block.
    fn values(&self, q: usize, columns: [&[u32; H]; 8], tw: &[(u64, u64)], out: &mut [u32]) {
        let mut a = [vz(); H];
        for (b, a) in a.as_chunks_mut().0.iter_mut().enumerate() {
            let x = transpose8x8_q(map(columns, |c| lanes(&c.as_chunks().0[b])));
            *a = from_fn::<V, 8, _>(|l| mul_shoup_m::<M>(x[l], self.twists[q][8 * b + l]))
        }
        dif_m::<M>(&mut a, tw);
        store_canon::<M>(&a, out)
    }
}
/// s[q] += sum_i y[i][q] x[i] mod 2^32 for the first N queries, each product over both halves of a lane. The
/// limbs are below 2^13, so a lane's two products are exact. Step i asks for the line at ahead(i).
#[inline(always)]
fn tile<const N: usize>(
    s: &mut [Four; GROUP],
    x: &[Four; CHUNK],
    y: &[[u32; GROUP]; CHUNK],
    ahead: impl Fn(usize) -> *const Line,
) {
    let mut sums: [Four; N] = from_fn(|q| s[q]);
    for i in 0..CHUNK {
        prefetch(ahead(i));
        for q in 0..N {
            let y = _mm512_set1_epi32(y[i][q] as i32);
            sums[q] = from_fn(|p| _mm512_add_epi32(sums[q][p], _mm512_madd_epi16(x[i][p], y)))
        }
    }
    for q in 0..N {
        s[q] = sums[q]
    }
}
/// Adds the value of three sums of limbs to the sums of the even and the odd places, modulo M. Over RUN keys
/// the sums of x0 y0, of x1 y1 and of x0 y1 + x1 y0 are at most 256 x 4,095^2, 256 x 2,047^2 and 512 x 4,095
/// x 2,047, all below 2^32, so each is known from its value modulo 2^32. A call adds less than 2^49, and 2^12
/// keys make 16 calls.
#[inline(always)]
fn widen<const M: u32>(wide: &mut [V; 2], [low, high, all]: [V; 3]) {
    let cross = _mm512_sub_epi32(_mm512_sub_epi32(all, low), high);
    for (odd, wide) in wide.iter_mut().enumerate() {
        let part =
            |x: V| if odd == 1 { _mm512_srli_epi64::<32>(x) } else { _mm512_and_si512(x, sp(0xffff_ffff)) };
        *wide =
            mac(mac(vadd(*wide, part(low)), part(cross), sp(1 << 12)), part(high), sp((1 << 24) % M as u64))
    }
}

impl KeyTable {
    /// The rows of each query's block, as vals[query][strip][position][8] over p.cols() values.
    fn blocks_of(&self, qs: &[(usize, usize)]) -> Buf<u32> {
        let p = &self.p;
        let (at0, at1) = rayon::join(|| Points::<Q>::new(p, 0, qs), || Points::<P2>::new(p, 1, qs));
        let (t, np, w0) = (qs.len(), p.npow(), p.half_cols(0));
        assert!(w0 % 8 == 0, "a strip lies in one half");
        // Each column of a row, modulo X^64 - y_q for each query: the matrix's columns, the powers and the
        // keys' columns in half 0, then the matrix's columns and the powers in half 1.
        let mut columns = Buf::<[u32; H]>::pooled(8 * p.strips() * t);
        columns.par_chunks_mut(t).with_max_len(1).enumerate().for_each(|(c, out)| {
            if c < PAIR_COLS {
                at0.fold(&pieces(&self.pairs.rows[0])[c..], PAIR_COLS, out)
            } else if c < PAIR_COLS + np {
                at0.power(p.pow_exp(c - PAIR_COLS) as usize, out)
            } else if c < w0 {
                at0.fold(&pieces(&self.rows)[c - PAIR_COLS - np..], KCOLS, out)
            } else if c < w0 + PAIR_COLS {
                at1.fold(&pieces(&self.pairs.rows[1])[c - w0..], PAIR_COLS, out)
            } else if c < p.cols() {
                at1.power(p.pow_exp(c - w0 - PAIR_COLS) as usize, out)
            } else {
                out.fill([0; H])
            }
        });
        let mut vals = Buf::<u32>::pooled(t * p.strips() * H * 8);
        vals.par_chunks_mut(H * 8).enumerate().for_each(|(i, out)| {
            let (q, strip) = (i / p.strips(), i % p.strips());
            let eight = from_fn(|l| &columns[(8 * strip + l) * t + q]);
            if 8 * strip < w0 {
                at0.values(q, eight, &self.tw[0], out)
            } else {
                at1.values(q, eight, &self.tw[1], out)
            }
        });
        vals
    }
    /// Each query's row over both halves, then its path: the siblings of each step of the tree, from the row
    /// up to the cap.
    pub fn open(&self, qs: &[(usize, usize)]) -> Vec<Vec<u64>> {
        if qs.is_empty() {
            return vec![];
        }
        let p = &self.p;
        let vals = self.blocks_of(qs);
        let open = |(&(k, sigma), vals): (&(usize, usize), &[u32])| {
            let g0 = sigma & !(H - 1);
            let (at, idx) = (p.index(k, g0), p.index(k, sigma));
            let mut out = row_at(p, vals, H, sigma - g0);
            let eight = |g: usize| hash_rows(p, &self.salt, vals, H, 8 * g, 8);
            let mut d: Vec<u64> = (0..H / 8).into_par_iter().flat_map_iter(eight).collect();
            let mut lev = 0;
            for (l, a) in p.steps() {
                let (src, first) = if l < p.base() {
                    (&d[..], at >> l)
                } else {
                    lev += 1;
                    (&self.tree[lev - 1][..], 0)
                };
                let me = idx >> l;
                for s in (me >> a << a..(me >> a << a) + (1 << a)).filter(|s| *s != me) {
                    out.extend_from_slice(&src[(s - first) * DIG..(s - first + 1) * DIG]);
                }
                if l + a < p.base() {
                    d = hash_level(p, &self.salt, a, &d);
                }
            }
            out
        };
        qs.par_iter().zip(vals.par_chunks(p.strips() * H * 8)).map(open).collect()
    }
}
