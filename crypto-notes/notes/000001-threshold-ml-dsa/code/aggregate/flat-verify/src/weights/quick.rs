//! The weights and sums on eight lanes.
//! `transform_weights` gives the weights Om of moraine-flat.md, section 5, step 4.
//! `pairs_at` gives sums of the form of `cl'` in moraine-flat.md, section 5, step 2.
use crate::fields8::F8;
use crate::fields8::Fp8;
use crate::fields8::SumFp8;
use crate::fields8::times_fp;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::matrix;
use crate::mldsa;
use crate::words::Best;
use crate::words::Words;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;

/// Entry `2^(8 - b) + i` is `zeta_(i 2^b)^(2^b)`, for the points `zeta` of the number-theoretic transform.
static POINT_POWERS: [u32; 512] = {
    let (mut t, mut x) = ([0; 512], 2usize);
    while x < 512 {
        let b = 8 - x.ilog2();
        t[x] = fq::powq(mldsa::ntt_point((x - (256 >> b)) << b), 1 << b);
        x += 1
    }
    t
};
/// Returns `Om(i) = eq(rho, i) prod_b (1 - xu_b + xu_b zeta_i^(2^b))` for `i < 256`, loosely reduced below 3 q.
///
/// Lane `l` of entry `s` holds the weight of `i = 32 l + s`.
pub fn transform_weights<W: Words>(rho: &[F; 8], xu: &[F; 8]) -> Vec<F8<W>> {
    // Factor b depends on i >> b alone. It is c0 + c1 zeta_i^(2^b), and bit b of i picks c0 and c1.
    let parts = |b: usize, bit: usize| {
        let e = if bit == 1 { rho[b] } else { F::ONE - rho[b] };
        (e - e * xu[b], e * xu[b])
    };
    let factor = |b: usize, i: usize| {
        let (c0, c1) = parts(b, i & 1);
        c0 + c1.scale(POINT_POWERS[(256 >> b) + i])
    };
    // Bits 7, 6 and 5 of i are bits 2, 1 and 0 of the lane, so one entry holds their product.
    let mut t = vec![F8::new(|l| factor(7, l >> 2) * factor(6, l >> 1) * factor(5, l))];
    // Each pass doubles the table: entry s takes factor b and the entry s / 2 of the pass before.
    for b in (0..5).rev() {
        let parts = [parts(b, 0), parts(b, 1)];
        let entry = |s: usize| {
            let z = W::load(&from_fn(|l| POINT_POWERS[(256 >> b) + (l << (5 - b)) + s] as u64));
            let (c0, c1) = parts[s & 1];
            let f = F8(from_fn(|c| W::splat(c0.0[c] as u64).mac(z, W::splat(c1.0[c] as u64))));
            t[s / 2].mul(&f.loose())
        };
        t = (0..2 * t.len()).map(entry).collect()
    }
    t
}
/// Returns the sum over `v < 4096` of `rho^v (first + X second)`, where `value(v)` gives the pair, each below 2^41.
pub fn pairs_at<W: Words>(value: impl Fn(usize) -> [u64; 2], rho: Fp) -> Fp {
    // Lane l takes the places 512 l + s. Sixteen places share a table of powers, and Horner's rule joins the runs.
    let mut powers = [Fp::ONE; 17];
    for i in 0..16 {
        powers[i + 1] = powers[i] * rho
    }
    let (times, mut h) = (powers.map(times_fp), Fp8::<W>::zero());
    for run in (0..32).rev() {
        let mut sum = SumFp8::zero().add_scaled(&h, &times[16]);
        for (i, w) in times[..16].iter().enumerate() {
            let v: [_; 8] = from_fn(|l| value(512 * l + 16 * run + i));
            sum.add_term(0, W::load(&v.map(|x| x[0])), w);
            sum.add_term(1, W::load(&v.map(|x| x[1])), w)
        }
        h = sum.loose()
    }
    // The lanes lie 512 places apart, so Horner's rule joins them with rho^512.
    let span = (0..5).fold(powers[16], |x, _| x * x);
    h.reduced().elements().into_iter().rev().fold(Fp::ZERO, |a, x| a * span + x)
}
/// The sum over the fields v of ciphertext i of `rho^v (2^o1 c1[v] + X 2^o2 c2[v])`, for fields of `kept` bits.
pub fn fields_at(ct: &[u8], [first, second]: [usize; 2], i: usize, rho: Fp) -> Fp {
    // The kernel takes values below 2^41 as they are, so this reader does not reduce the fields modulo p.
    let field = |at: usize, bits: usize| {
        // Near the end of ct fewer than 8 bytes remain, and the tail reads those alone.
        let tail = || ct.iter().skip(at / 8).rev().fold(0, |x, b| x << 8 | *b as u64);
        let word =
            ct.get(at / 8..).and_then(|b| b.first_chunk()).map_or_else(tail, |b| u64::from_le_bytes(*b));
        // The shift by 41 - bits is the factor 2^o_h.
        (word >> (at % 8) & ((1 << bits) - 1)) << (fp::BITS as usize - bits)
    };
    let pair = |v: usize| [field(v * (first + second), first), field(v * (first + second) + first, second)];
    pairs_at::<Best>(|v| pair(v + matrix::DEGREE * i), rho)
}
