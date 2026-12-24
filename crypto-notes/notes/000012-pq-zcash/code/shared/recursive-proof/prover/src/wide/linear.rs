//! From bits and words to one row (L3, L4), for a wide table: 128 rows, of which the glue reads only the last ones.
use crate::field::*;
use crate::prove::{fold1, sum_msg, Stop};
use crate::simd::V;
use crate::wide::glue::Glue;
use crate::wide::table::{fold_quarters, prefetch, Tiles};

/// u[128 n + q] = sum_i x^i z[128 i + q]^(2^n): the sum over a row of its words, with weights raised to 2^n.
fn conjugates(z: &[F], rows: usize) -> Vec<F> {
    let mut o = vec![F::ZERO; 64 * 128];
    for q in (0..rows).step_by(8) {
        let mut s: Vec<F8> = (0..64).map(|i| F8::from_fn(|l| z[128 * i + q + l])).collect();
        for n in 0..64 {
            let mut w = W8::zero();
            for (i, s) in s.iter_mut().enumerate() {
                w.fmak(*s, V::splat64(1 << i));
                *s = s.mul(*s);
            }
            o[128 * n + q..][..8].copy_from_slice(&w.red().un());
        }
    }
    o
}

/// The map e -> sum_n c[n] e^(2^n), which is linear over the bits.
fn conjugate_map(c: &[F]) -> LinMap {
    let mut img = vec![];
    for g in 0..24 {
        let mut e = F8::from_fn(|l| F(std::array::from_fn(|w| ((w == g / 8) as u64) << (8 * (g & 7) + l))));
        let mut w = W8::zero();
        for c in c {
            w.fma(e, F8::all(c));
            e = e.mul(e);
        }
        img.extend(w.red().un());
    }
    LinMap::new(&img)
}

/// The first row with a weight from the glue, rounded down, and the first row of the upper half.
const FIRST: usize = 80;
const UPPER: usize = 64;

/// The words of a row summed over the copies with the weights k, for four blocks without their copy bits and both parities.
#[inline(always)]
fn over_copies(row: &[V], k: &[F8]) -> F8 {
    let mut a = [[V::zero(); 4]; 6];
    for (i, c) in row.chunks_exact(k.len()).enumerate() {
        for (w, k) in c.iter().zip(k) {
            for l in 0..3 {
                a[l][i] = a[l][i].xor(w.clmul::<0>(k.0[l]));
                a[3 + l][i] = a[3 + l][i].xor(w.clmul::<1>(k.0[l]));
            }
        }
    }
    W8(a.map(fold_quarters)).red()
}

/// The lower and the upper half of the rows of a tile, each folded with the weights co, eight positions to an entry.
fn fold_rows(t: &Tiles, tile: usize, co: &[F], o: &mut [[F8; 2]]) {
    for g in (0..512).step_by(32) {
        for h in 0..2 {
            let mut a = [[V::zero(); 6]; 32];
            let end = if h == 0 { UPPER } else { t.rows };
            for r in (UPPER * h..end).step_by(2) {
                let (c, e) = (co[r & 63], if r + 1 < end { co[r + 1 & 63] } else { F::ZERO });
                let k: [V; 3] = std::array::from_fn(|l| V::splat128(crate::simd::X::new(c.0[l], e.0[l])));
                let (x, y) = (&t.vectors(tile, r)[g..g + 32], &t.vectors(tile, (r + 1).min(end - 1))[g..g + 32]);
                let next = if r + 4 < t.rows {
                    t.row(tile, r + 4).wrapping_add(g)
                } else {
                    t.row(tile, r + 4 - t.rows).wrapping_add(g + 32)
                };
                for i in 0..32 {
                    prefetch(next.wrapping_add(i));
                    prefetch(next.wrapping_add(512 + i));
                    for l in 0..3 {
                        a[i][l] = a[i][l].xor3(x[i].clmul::<0>(k[l]), y[i].clmul::<16>(k[l]));
                        a[i][3 + l] = a[i][3 + l].xor3(x[i].clmul::<1>(k[l]), y[i].clmul::<17>(k[l]));
                    }
                }
            }
            for i in 0..32 {
                o[g + i][h] = W8(a[i]).red();
            }
        }
    }
}

/// What the zero check leaves for the linear claim.
pub struct Claim<'a> {
    /// the sums of the bits over blocks and the parity of the word, at 128 bit + row
    pub bits: &'a [F],
    /// challenges: L1; the two of L3; on the glue rows
    pub ell: &'a [F],
    pub sigma: [F; 2],
    pub rows: &'a [F],
    /// the weight of block u is tile[u / 2048] within[u / 2 mod 1024] eq(unit, u mod 2)
    pub tile: &'a [F],
    pub within: &'a [F],
    pub unit: F,
    /// coefficients of the matrices, and the weights of the public words
    pub coef: &'a [F],
    pub public: &'a [F],
    /// the value of the claim on the glue and the public words, if it is to be checked
    pub value: Option<F>,
}

/// L4: seven sum rounds on the row index. Returns the folded row, of length dim, and its weights, of length 2^m0.
pub fn rows(
    g: &Glue,
    t: &Tiles,
    c: &Claim,
    halves: &mut [[F8; 2]],
    glue: &mut Vec<[F8; 2]>,
    dim: usize,
    m0: usize,
    send: &mut dyn FnMut(&[F; 2]) -> Result<F, Stop>,
) -> Result<(Vec<F>, Vec<F>), Stop> {
    let (kb, n) = (g.kb, t.rows - UPPER);
    // The glue: columns of the upper rows, eight to an entry, as (weight, word). The first columns are summed over the copies.
    let local = g.slots;
    let columns = local + g.positions.len();
    let scale = c.ell.iter().fold(F::ONE, |s, x| s * *x);
    glue.clear();
    glue.resize(columns.div_ceil(8) * n, [F8::zero(); 2]);
    let mut add = |col: usize, r: usize, x: F| {
        let p = &mut glue[col / 8 * n + r - UPPER][0] as *mut F8 as *mut u64;
        (0..3).for_each(|l| unsafe { *p.add(8 * l + col % 8) ^= x.0[l] });
    };
    g.weigh(&c.coef.iter().map(|x| *x * scale).collect::<Vec<_>>(), c.rows, &mut add);
    for (i, e) in c.public.iter().enumerate() {
        add(g.slots + (i & 1), (168 + i) / 2, *e * scale);
    }
    let copy = eq_table(&c.rows[..kb], F::ONE);
    let k: Vec<F8> = copy.chunks(4).map(|c| F8::from_fn(|l| c[l / 2])).collect();
    let (summed, single) = glue.split_at_mut(local / 8 * n);
    for (tile, o) in summed.chunks_mut(n * 512 >> kb).enumerate() {
        for r in 0..n {
            for (c, o) in t.vectors(tile, UPPER + r).chunks_exact(4 * k.len()).zip(o.chunks_mut(n)) {
                o[r][1] = over_copies(c, &k);
            }
        }
    }
    for (o, p) in single.chunks_mut(n).zip(g.positions.chunks(8)) {
        let run = p.len() == 8 && p[0] % 8 == 0 && p.windows(2).all(|w| w[1] == w[0] + 1);
        for (r, o) in o.iter_mut().enumerate() {
            let at = |p: u32| t.word(UPPER + r, p as usize);
            o[1].0[0] = match run {
                true => unsafe { V::load(at(p[0])) },
                false => V::from_words(std::array::from_fn(|l| p.get(l).map_or(0, |p| unsafe { *at(*p) }))),
            };
        }
    }
    let first = FIRST - UPPER;
    if let Some(v) = c.value {
        let mut s = W8::zero();
        glue.iter().for_each(|p| s.fma(p[0], p[1]));
        if s.sum() != v * scale {
            return Err(Stop::Invalid);
        }
    }
    // The bits: 64 conjugate claims on the rows.
    let er = eq_table(&c.ell[1..], F::ONE);
    let mut ring = vec![F::ZERO; 64 * 128];
    for q in 0..128 {
        let (mut a, mut b) = (c.sigma[0] * er[q], (c.sigma[1] * er[q]).frob(32));
        for i in 0..32 {
            (ring[128 * i + q], ring[128 * (i + 32) + q]) = (a, b);
            (a, b) = (a.sq(), b.sq());
        }
    }
    let mut sums = conjugates(c.bits, t.rows);
    let mut theta = vec![];
    let nil = [F8::zero(); 2];
    for b in 0..7 {
        // one pass folds each group of columns at the last challenge, and sums the next message; rows below skip have no weight
        let (len, skip, x) = (n.div_ceil(1 << b), first >> b, theta.last().map(F8::all));
        let mut w = [W8::zero(); 2];
        for c in glue.chunks_mut(n) {
            if let Some(x) = x {
                let old = n.div_ceil(1 << (b - 1));
                for k in 0..len {
                    let (p, q) = (c[2 * k], if 2 * k + 1 < old { c[2 * k + 1] } else { nil });
                    c[k] = [if k < skip { F8::zero() } else { p[0].fold(q[0], x) }, p[1].fold(q[1], x)];
                }
            }
            for p in c[..if b < 6 { len } else { 0 }].chunks(2).skip(skip / 2) {
                let (p, q) = (p[0], *p.get(1).unwrap_or(&nil));
                w[0].fma(p[0], p[1]);
                w[1].fma(p[0].add(q[0]), p[1].add(q[1]));
            }
        }
        if b < 6 {
            let h = sum_msg(&ring, &sums);
            let x = send(&[h[0] + w[0].sum(), h[1] + w[1].sum()])?;
            theta.push(x);
            (ring, sums) = (fold1(&ring, x), fold1(&sums, x));
        }
    }
    let [mut weight, upper]: [Vec<F>; 2] = [0, 1].map(|i| glue.chunks(n).flat_map(|c| c[0][i].un()).take(columns).collect());
    // The last round joins the two halves. The glue has no weight on the lower one.
    let co = eq_table(&theta, F::ONE);
    for (tile, o) in halves.chunks_mut(512).take(t.used).enumerate() {
        fold_rows(t, tile, &co, o);
    }
    let halves = &halves[..512 * t.used];
    let copy8 = F8::pack(&copy.iter().flat_map(|x| [*x, *x]).collect::<Vec<_>>());
    let mut lower = vec![];
    for c in halves.chunks(copy8.len()).take(local / 2) {
        let mut s = W8::zero();
        c.iter().zip(&copy8).for_each(|(p, k)| s.fma(p[0], *k));
        let s = s.red();
        lower.extend([0x55, 0xaa].map(|m| s.mask(m).un().iter().fold(F::ZERO, |a, b| a + *b)));
    }
    lower.extend(g.positions.iter().map(|&p| halves[p as usize / 8][0].un()[p as usize % 8]));
    let h = sum_msg(&ring, &sums);
    let x = send(&[h[0], h[1] + dot(&weight, &lower) + dot(&weight, &upper)])?;
    weight.iter_mut().for_each(|e| *e *= x);
    let (map, x) = (conjugate_map(&fold1(&ring, x)), F8::all(&x));
    let mut f = Vec::with_capacity(dim.next_multiple_of(4096));
    for p in halves {
        f.extend(p[0].fold(p[1], x).un());
    }
    f.resize(dim, F::ZERO);
    let low = eq_table(&[c.ell[0], c.unit], F::ONE);
    let base: Vec<F8> = (0..512).map(|g| F8::from_fn(|l| low[l & 3] * c.within[2 * g + l / 4])).collect();
    let mut a = Vec::with_capacity(1 << m0);
    for (tile, e) in c.tile.iter().enumerate() {
        let e = F8::all(e);
        for (i, b) in base.iter().enumerate() {
            let q = 2 * ((512 * tile + i) >> (kb - 2));
            let v = match q < local {
                true => F8::all(&weight[q]).mask(0x55).add(F8::all(&weight[q + 1]).mask(0xaa)).mul(copy8[i % copy8.len()]),
                false => F8::zero(),
            };
            a.extend(b.mul(e).un().iter().zip(v.un()).map(|(u, v)| v + map.elem(u)));
        }
    }
    for (p, e) in g.positions.iter().zip(&weight[local..]) {
        a[*p as usize] += *e;
    }
    Ok((f, a))
}
