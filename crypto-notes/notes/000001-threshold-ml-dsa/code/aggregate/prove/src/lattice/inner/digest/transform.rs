//! The digest's sums of products, over both primes at once. All values are residues modulo P = q q', which
//! has 46 bits, on eight lanes with 52-bit multiplies. A product of two elements of degree below 4,096 is
//! fixed by its values at the 8,192 roots of X^8192 - 1. So each signer's rows and digits are taken to these
//! points, the products are summed there, and only the sums are taken back.
//!
//! The transform splits X^(2 k) - w^2 into X^k - w and X^k + w. A position has 13 bits. The top bit names the
//! split (0 for X^4096 - 1, 1 for X^4096 + 1), and the others are those of the coefficient 16 u + t. The
//! layer on a bit works in blocks, and the bits above it give a block's number j and its root ROOTS[j].

use super::P;
use super::Poly;
use crate::boolean::arr::from_fn;
use crate::boolean::simd::transpose8x8_q;
use crate::lattice::fq::GENS;
use crate::lattice::fq::P2;
use crate::lattice::fq::Q;
use crate::lattice::fq::V;
use crate::lattice::fq::invm;
use crate::lattice::fq::mac;
use crate::lattice::fq::powm;
use crate::lattice::fq::sp;
use crate::lattice::fq::vadd;
use crate::lattice::fq::vz;
use crate::lattice::inner::key_table::crt;
use aggregate_simd::isa::*;

/// The coefficients of a ring element.
pub(super) const RING: usize = 4096;
/// The low 52 bits.
const LOW: u64 = (1 << 52) - 1;
/// After eight layers a row fills 64 vectors. Place 32 s + 16 h + c holds, in lane l, the position u = 128 h
/// + 16 l + c of split s.
pub(super) const PLACES: usize = 64;

/// a b modulo P.
const fn mul(a: u64, b: u64) -> u64 {
    (a as u128 * b as u128 % P as u128) as u64
}
/// A constant w below m with w' = floor(w 2^52 / m). For x below 2^52, x w - floor(x w' / 2^52) m lies in [0,
/// 2 m).
type Factor = [u64; 2];
/// w in Factor's form for the modulus m.
const fn factor(w: u64, m: u64) -> Factor {
    [w, (((w as u128) << 52) / m as u128) as u64]
}
/// A root of unity of order 8,192 modulo both primes, to the power of the index with its 12 bits reversed.
static ROOTS: [Factor; RING] = {
    let root = crt(powm(GENS[0], (Q as u64 - 1) >> 13, Q), powm(GENS[1], (P2 as u64 - 1) >> 13, P2));
    let (mut t, mut i, mut w) = ([[0; 2]; RING], 0, 1);
    while i < RING {
        t[((i as u16).reverse_bits() >> 4) as usize] = factor(w, P);
        w = mul(w, root);
        i += 1
    }
    assert!(w == P - 1);
    t
};
/// The roots of four layers from block j on, with a block j for each lane: j, then 2 j + x, 4 j + x and 8 j +
/// x.
pub(super) type Set = [[V; 2]; 15];
/// The sets of the three passes: one for each split, one for each split and top bit of u, and one for each
/// place.
pub(super) static SETS: [Set; 6 + PLACES] = {
    let mut t = [[[lanes([0; 8]); 2]; 15]; 6 + PLACES];
    let mut i = 0;
    while i < 15 * t.len() {
        let (set, e) = (i / 15, i % 15);
        let (first, step) = match set {
            0..2 => (set, 0),
            2..6 => (8 * (set - 2), 1),
            _ => (128 * ((set - 6) / 16) + (set - 6) % 16, 16),
        };
        let blocks = 1 << (e + 1).ilog2();
        let (mut w, mut l) = ([[0; 8]; 2], 0);
        while l < 8 {
            [w[0][l], w[1][l]] = ROOTS[(first + step * l) * blocks + e + 1 - blocks];
            l += 1
        }
        t[set][e] = [lanes(w[0]), lanes(w[1])];
        i += 1
    }
    t
};

/// Eight words as lanes.
#[inline(always)]
const fn lanes(x: [u64; 8]) -> V {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// The lanes as eight words.
#[inline(always)]
fn words(x: V) -> [u64; 8] {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// acc plus the high 52 bits of the 104-bit product a b, lane by lane.
#[inline(always)]
pub(super) fn high(acc: V, a: V, b: V) -> V {
    _mm512_madd52hi_epu64(acc, a, b)
}

/// Inside the transform only a lane's low 52 bits count, since the multiplies read no others. They hold an
/// integer modulo 2^52. A value that the next layer only adds may be negative. It starts below 3 P and grows
/// by at most P a layer, so before the twelfth layer its size is below UP P. A value that is multiplied next
/// must not be negative, so it takes the offset UP P and lies in [0, (2 UP + 2) P), which is below 2^51.
pub(super) const UP: u64 = 14;
// A value starts below 3 P and eleven layers add at most 11 P, so UP covers it, and a value that is
// multiplied stays below 2^51.
const _: () = assert!(3 + 11 <= UP && (2 * UP + 2) * P < 1 << 51);
/// The offset of a butterfly's results, as minus its count of P: UP P is added to a value that is multiplied
/// next, and P is taken from the others.
#[inline(always)]
pub(super) fn lift(multiplied: bool) -> V {
    sp(if multiplied { UP.wrapping_neg() } else { 1 })
}
/// (r + a, r - a) with r = x w mod P in [0, 2 P), plus the offset. The second value is minus that of the
/// usual butterfly. The sign holds for a whole block and is the same in both factors of a product, so it
/// cancels there.
#[inline(always)]
fn butterfly(a: V, x: V, w: &[V; 2], lift: V) -> (V, V) {
    let sum = mac(mac(a, x, w[0]), high(lift, x, w[1]), sp((1 << 52) - P));
    (sum, mac(sum, a, sp((1 << 52) - 2)))
}
/// The layer that pairs x[i] with x[i + H]. Both results are multiplied next if i has the bit of the next
/// layer.
#[inline(always)]
fn layer<const H: usize>(x: &mut [V; 16], set: &Set, last: V) {
    for n in 0..8 {
        let i = n / H * 2 * H + n % H;
        let lift = if H == 1 { last } else { lift(i & (H / 2) != 0) };
        (x[i], x[i + H]) = butterfly(x[i], x[i + H], &set[8 / H - 1 + n / H], lift)
    }
}
/// Four layers on the bits of the index, with the offset last for the results.
#[inline(always)]
pub(super) fn four_layers(x: &mut [V; 16], set: &Set, last: V) {
    layer::<8>(x, set, last);
    layer::<4>(x, set, last);
    layer::<2>(x, set, last);
    layer::<1>(x, set, last)
}
/// The eight layers on the bits of u, in both splits. load(v) gives the values at u = 8 v.. below 3 P, and
/// put(place, x) takes the results, which carry the offset last. After four layers the lanes change from bits
/// 0 to 2 of u, which are still to do, to bits 4 to 6.
#[inline(always)]
pub(super) fn eight_layers(load: impl Fn(usize) -> V, last: V, mut put: impl FnMut(usize, V)) {
    let mut mid = [[vz(); 16]; 4];
    for g in 0..2 {
        let x: [V; 16] = from_fn(|h| load(2 * h + g));
        for split in 0..2 {
            let mut x = x;
            four_layers(&mut x, &SETS[split], lift(g == 1));
            for top in 0..2 {
                mid[2 * split + top][8 * g..8 * g + 8]
                    .copy_from_slice(&transpose8x8_q(from_fn(|h| x[8 * top + h])))
            }
        }
    }
    for b in 0..4 {
        let mut x = mid[b];
        four_layers(&mut x, &SETS[2 + b], last);
        for c in 0..16 {
            put(16 * b + c, x[c])
        }
    }
}
/// Values 8 v to 8 v + 7 of a row, as lanes.
#[inline(always)]
pub(super) fn wide<T: Copy + Into<u64>>(row: &[T; 256], v: usize) -> V {
    let x = &row.as_chunks::<8>().0[v];
    lanes(from_fn(|l| x[l].into()))
}
/// The row with these residues, x below q and y below q', as a load for eight_layers. It is x + q k with k =
/// (y - x) / q mod q' in [0, 2 q'), so it is below 2 P + q. The difference is taken as y + (q' - 1) x, below
/// 2^47.
#[inline(always)]
pub(super) fn join<'a>(mod_q: &'a Poly, mod_p: &'a Poly) -> impl Fn(usize) -> V + 'a {
    const INVERSE: Factor = factor(invm(Q % P2, P2) as u64, P2 as u64);
    move |v| {
        let x = wide(mod_q, v);
        let d = mac(wide(mod_p, v), x, sp(P2 as u64 - 1));
        mac(mac(x, d, sp(INVERSE[0] * Q as u64)), high(vz(), d, sp(INVERSE[1])), sp((1 << 52) - P))
    }
}

/// [0, 2 P) into [0, P).
#[inline(always)]
pub(super) fn below(x: u64) -> u64 {
    x.min(x.wrapping_sub(P))
}
/// x w mod P, for x below 2^52.
#[inline(always)]
fn times(x: u64, w: Factor) -> u64 {
    let t = ((x as u128 * w[1] as u128) >> 52) as u64;
    below(x.wrapping_mul(w[0]).wrapping_sub(t.wrapping_mul(P)))
}
/// The total of some sums (low, high), divided by the count N of points, modulo P. The low total carries into
/// the high one at each part, so the count of parts is free. The whole total must stay below 2^116, which
/// 2^14 products below (30 P)^2 < 2^102 do.
pub(super) fn total<const N: u64>(parts: impl Iterator<Item = [V; 2]>) -> [u64; 8] {
    let units: [Factor; 3] = const {
        assert!((P - 1).is_multiple_of(N));
        let unit = P - (P - 1) / N;
        [factor(unit, P), factor(mul(unit, 1 << 52), P), factor(mul(mul(unit, 1 << 52), 1 << 52), P)]
    };
    let (mut low, mut top) = (vz(), vz());
    for [l, h] in parts {
        let sum = vadd(low, _mm512_and_si512(l, sp(LOW)));
        top = vadd(vadd(top, h), vadd(_mm512_srli_epi64::<52>(l), _mm512_srli_epi64::<52>(sum)));
        low = _mm512_and_si512(sum, sp(LOW))
    }
    let (low, top) = (words(low), words(top));
    from_fn(|l| {
        below(below(times(low[l], units[0]) + times(top[l] & LOW, units[1])) + times(top[l] >> 52, units[2]))
    })
}
/// From the values at a split's points to f.len() times the coefficients: 4,096 in the ring, and 256 in the
/// module, whose points are those of the ring's layers on u. For j > 0, -1 / ROOTS[j] is the root at j's
/// mirror place among the indices of its length.
pub(super) fn backward(f: &mut [u64], split: usize) {
    let bits = f.len().ilog2() as usize;
    for l in 0..bits {
        for (j, block) in f.chunks_exact_mut(2 << l).enumerate() {
            let j = (split << (bits - 1 - l)) + j;
            let w = if j == 0 { const { factor(P - 1, P) } } else { ROOTS[(3 << j.ilog2()) - 1 - j] };
            let (a, b) = block.split_at_mut(1 << l);
            for (a, b) in a.iter_mut().zip(b) {
                (*a, *b) = (below(*a + *b), times(*b + P - *a, w))
            }
        }
    }
}
