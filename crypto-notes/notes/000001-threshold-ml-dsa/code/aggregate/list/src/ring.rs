//! The ring of ML-DSA on registers: the transform, products, unpacking and hints. A polynomial fills sixteen registers.
use crate::lanes::*;

/// A polynomial or its transform, in the order of FIPS 204.
pub type Poly = [V; 16];

/// A row of an expanded key in the order in which a check reads it: for each register, five entries of A and one of
/// 2^13 t1.
pub type Row = [[V; 6]; 16];

/// A twelfth of an expanded key. A signature takes twelve transforms, and each asks the memory for a part of the next key.
pub type Ahead = [V; 48];

pub const Q: i32 = 8380417;
const GAMMA1: i32 = 1 << 19;
const GAMMA2: i32 = (Q - 1) / 32;
const BETA: i32 = 196;

/// The polynomial zero.
pub const ZERO: Poly = [from_i32([0; 16]); 16];

/// A factor in (-q/2, q/2), with the nearest integer to 2^32 times the factor over q.
type Factor = [i32; 2];

const fn factor(z: i64) -> Factor {
    let z = z.rem_euclid(Q as i64);
    let z = if z > Q as i64 / 2 { z - Q as i64 } else { z };
    [z as i32, ((z << 33) + Q as i64).div_euclid(2 * Q as i64) as i32]
}

/// 1753 to the power i with its eight bits reversed (Appendix B of FIPS 204).
const fn zeta(i: usize) -> i64 {
    let (mut power, mut e) = (1, (i as u8).reverse_bits());
    while e > 0 {
        power = power * 1753 % Q as i64;
        e -= 1;
    }
    power
}

/// The factors of the four layers that pair whole registers.
const fn outer(sign: i64) -> [Factor; 16] {
    let (mut out, mut i) = ([[0; 2]; 16], 0);
    while i < 16 {
        out[i] = factor(sign * zeta(i));
        i += 1;
    }
    out
}
const OUTER: [Factor; 16] = outer(1);
const OUTER_BACK: [Factor; 16] = outer(-1);

/// The places of 32 coefficients in two registers for a layer that pairs them at this distance. The first register
/// holds the lower one of each pair. The distance 16 gives the natural order.
const fn layout(distance: usize) -> [usize; 32] {
    let (mut out, mut i, mut n) = ([0; 32], 0, 0);
    while i < 32 {
        if i & distance == 0 {
            (out[n], out[n + 16]) = (i, i + distance);
            n += 1;
        }
        i += 1;
    }
    out
}

/// The move from one layout to another.
const fn shuffle(from: usize, to: usize) -> [V; 2] {
    let (from, to) = (layout(from), layout(to));
    let (mut out, mut place) = ([[0; 16]; 2], 0);
    while place < 32 {
        let mut j = 0;
        while from[j] != to[place] {
            j += 1;
        }
        out[place / 16][place % 16] = j as i32;
        place += 1;
    }
    [from_i32(out[0]), from_i32(out[1])]
}
static DOWN: [[V; 2]; 5] = [shuffle(16, 8), shuffle(8, 4), shuffle(4, 2), shuffle(2, 1), shuffle(1, 16)];
static UP: [[V; 2]; 5] = [shuffle(16, 1), shuffle(1, 2), shuffle(2, 4), shuffle(4, 8), shuffle(8, 16)];

/// The factors of the four layers inside registers, at the distances 8, 4, 2 and 1, for each pair of registers.
const fn inner(back: bool) -> [[[V; 2]; 8]; 4] {
    let (mut out, mut n) = ([[[from_i32([0; 16]); 2]; 8]; 4], 0);
    while n < 32 {
        let (layer, pair) = (n / 8, n % 8);
        let distance = 8 >> layer;
        let (places, groups) = (layout(distance), 128 / distance);
        let (mut both, mut s) = ([[0; 16]; 2], 0);
        while s < 16 {
            let group = (32 * pair + places[s]) / (2 * distance);
            let z = factor(if back { -zeta(2 * groups - 1 - group) } else { zeta(groups + group) });
            (both[0][s], both[1][s]) = (z[0], z[1]);
            s += 1;
        }
        out[layer][pair] = [from_i32(both[0]), from_i32(both[1])];
        n += 1;
    }
    out
}
static INNER: [[[V; 2]; 8]; 4] = inner(false);
static INNER_BACK: [[[V; 2]; 8]; 4] = inner(true);

/// The last layer of the inverse transform divides by 256 and multiplies by 2^32.
const LAST: [Factor; 2] = [factor(16382), factor(-16382 * zeta(1))];

#[inline(always)]
fn fetch(line: &V) {
    _mm_prefetch::<_MM_HINT_T1>(core::ptr::from_ref(line).cast());
}

/// The odd words, also in the even places.
#[inline(always)]
fn odd(a: V) -> V {
    _mm512_shuffle_epi32::<0xf5>(a)
}

/// The high halves of the 64-bit words of two registers, for the even and the odd places.
#[inline(always)]
fn high(even: V, odd: V) -> V {
    _mm512_mask_shuffle_epi32::<0xf5>(odd, 0x5555, even)
}

/// The product with a factor, in (-q/4, 5q/4), for any word b.
#[inline(always)]
fn times(b: V, [z, scaled]: [V; 2]) -> V {
    let quotient = high(_mm512_mul_epi32(b, scaled), _mm512_mul_epi32(odd(b), odd(scaled)));
    _mm512_sub_epi32(_mm512_mullo_epi32(b, z), _mm512_mullo_epi32(quotient, all(Q)))
}

#[inline(always)]
fn moved(x: V, y: V, [a, b]: [V; 2]) -> (V, V) {
    (_mm512_permutex2var_epi32(x, a, y), _mm512_permutex2var_epi32(x, b, y))
}

/// From (-q, q) to [0, q).
#[inline(always)]
fn lifted(x: V) -> V {
    _mm512_min_epu32(x, _mm512_add_epi32(x, all(Q)))
}

/// From any word to [0, q).
#[inline(always)]
fn reduced(x: V) -> V {
    let quotient = _mm512_srai_epi32::<22>(_mm512_add_epi32(_mm512_srai_epi32::<1>(x), all(1 << 21)));
    lifted(_mm512_sub_epi32(x, _mm512_mullo_epi32(quotient, all(Q))))
}

/// The transform (Algorithm 41) of values in (-q, q), with results in [0, q).
#[inline(never)]
pub fn ntt(p: &mut Poly, ahead: &Ahead) {
    let mut r = *p;
    macro_rules! layers {
        ($($h:expr),*) => {$(
            for n in 0..8 {
                let (group, i) = (n / $h, n + $h * (n / $h));
                let t = times(r[i + $h], OUTER[8 / $h + group].map(all));
                (r[i], r[i + $h]) = (_mm512_add_epi32(r[i], t), _mm512_sub_epi32(r[i], t));
            }
        )*};
    }
    layers!(8, 4, 2, 1);
    for layer in 0..4 {
        for pair in 0..8 {
            fetch(&ahead[8 * layer + pair]);
            let (x, y) = moved(r[2 * pair], r[2 * pair + 1], DOWN[layer]);
            let t = times(y, INNER[layer][pair]);
            (r[2 * pair], r[2 * pair + 1]) = (_mm512_add_epi32(x, t), _mm512_sub_epi32(x, t));
        }
    }
    for pair in 0..8 {
        ahead[32 + 2 * pair..][..2].iter().for_each(fetch);
        let (x, y) = moved(r[2 * pair], r[2 * pair + 1], DOWN[4]);
        (p[2 * pair], p[2 * pair + 1]) = (reduced(x), reduced(y));
    }
}

/// The inverse transform (Algorithm 42) of values in (-q, q), times 2^32, with results in [0, q). Sums of 256 such
/// values fit a word, and so do sums of 128 products.
#[inline(always)]
fn back(r: &mut Poly, ahead: &Ahead) {
    for layer in 0..4 {
        for pair in 0..8 {
            fetch(&ahead[8 * layer + pair]);
            let (x, y) = moved(r[2 * pair], r[2 * pair + 1], UP[layer]);
            r[2 * pair] = _mm512_add_epi32(x, y);
            r[2 * pair + 1] = times(_mm512_sub_epi32(x, y), INNER_BACK[3 - layer][pair]);
        }
    }
    for pair in 0..8 {
        (r[2 * pair], r[2 * pair + 1]) = moved(r[2 * pair], r[2 * pair + 1], UP[4]);
    }
    macro_rules! layers {
        ($($h:expr),*) => {$(
            for n in 0..8 {
                let (group, i) = (n / $h, n + $h * (n / $h));
                let (x, y) = (r[i], r[i + $h]);
                r[i] = _mm512_add_epi32(x, y);
                r[i + $h] = times(_mm512_sub_epi32(x, y), OUTER_BACK[16 / $h - 1 - group].map(all));
            }
        )*};
    }
    layers!(1, 2, 4);
    let settled = |x: V| {
        let x = lifted(x);
        _mm512_min_epu32(x, _mm512_sub_epi32(x, all(Q)))
    };
    for i in 0..8 {
        ahead[32 + 2 * i..][..2].iter().for_each(fetch);
        let (x, y) = (r[i], r[i + 8]);
        r[i] = settled(times(_mm512_add_epi32(x, y), LAST[0].map(all)));
        r[i + 8] = settled(times(_mm512_sub_epi32(x, y), LAST[1].map(all)));
    }
}

/// One row of A z - c 2^13 t1, in [0, q), from transforms with values in [0, q).
#[inline(never)]
pub fn row(key: &Row, z: &[Poly; 5], c: &Poly, ahead: &Ahead) -> Poly {
    let mut r = ZERO;
    for i in 0..16 {
        let zero = _mm512_setzero_si512();
        let mut even = _mm512_sub_epi64(zero, _mm512_mul_epi32(c[i], key[i][5]));
        let mut other = _mm512_sub_epi64(zero, _mm512_mul_epi32(odd(c[i]), odd(key[i][5])));
        for s in 0..5 {
            even = _mm512_add_epi64(even, _mm512_mul_epi32(key[i][s], z[s][i]));
            other = _mm512_add_epi64(other, _mm512_mul_epi32(odd(key[i][s]), odd(z[s][i])));
        }
        // Montgomery's reduction divides by 2^32. The number is the inverse of q modulo 2^32.
        let cleared =
            |x: V| _mm512_sub_epi32(x, _mm512_mul_epi32(_mm512_mul_epi32(x, all(58728449)), all(Q)));
        r[i] = high(cleared(even), cleared(other));
    }
    back(&mut r, ahead);
    r
}

/// For sixteen fields of this many bits: the four bytes in which each starts, and its shift.
const fn fields(bits: usize) -> [V; 2] {
    let (mut bytes, mut shifts, mut i) = ([0; 16], [0; 16], 0);
    while i < 16 {
        bytes[i] = (bits * i / 8) as i32 * 0x01010101 + 0x03020100;
        shifts[i] = (bits * i % 8) as i32;
        i += 1;
    }
    [from_i32(bytes), from_i32(shifts)]
}

/// The 256 fields of BITS bits from this place on. The bytes must reach 64 past the start of the last sixteen fields.
#[inline(always)]
fn unpacked<const BITS: usize>(bytes: &[u8], at: usize) -> Poly {
    let [from, shifts] = const { fields(BITS) };
    core::array::from_fn(|i| {
        let spread = _mm512_permutexvar_epi8(from, window(bytes, at + 2 * BITS * i));
        _mm512_and_si512(_mm512_srlv_epi32(spread, shifts), all((1 << BITS) - 1))
    })
}

/// A polynomial of z, and whether all its coefficients are smaller in size than gamma1 - beta.
#[inline(always)]
pub fn response(bytes: &[u8], at: usize) -> (Poly, bool) {
    let (fields, mut short) = (unpacked::<20>(bytes, at), 0xffff);
    for field in fields {
        short &= _mm512_cmpgt_epi32_mask(field, all(BETA))
            & _mm512_cmplt_epi32_mask(field, all(2 * GAMMA1 - BETA));
    }
    (fields.map(|field| _mm512_sub_epi32(all(GAMMA1), field)), short == 0xffff)
}

/// A polynomial of 2^13 t1.
#[inline(always)]
pub fn key_part(bytes: &[u8], at: usize) -> Poly {
    unpacked::<10>(bytes, at).map(_mm512_slli_epi32::<13>)
}

/// UseHint (Algorithm 40) on sixteen values in [0, q), packed as w1Encode packs them.
#[inline(always)]
pub fn use_hints(hints: u16, r: V) -> u64 {
    let r1 = _mm512_srai_epi32::<9>(_mm512_add_epi32(r, all(GAMMA2 - 1)));
    let r1 = _mm512_srai_epi32::<24>(_mm512_mullo_epi32(r1, all(16401)));
    // Here r1 reaches 16 where the standard has 0. No value lies above that centre, so its hints step down.
    let up = _mm512_cmpgt_epi32_mask(r, _mm512_mullo_epi32(r1, all(2 * GAMMA2)));
    let r1 = _mm512_mask_add_epi32(r1, hints & up, r1, all(1));
    let r1 = _mm512_and_si512(_mm512_mask_sub_epi32(r1, hints & !up, r1, all(1)), all(15));
    let pairs = _mm512_or_si512(r1, _mm512_srli_epi64::<28>(r1));
    _mm_cvtsi128_si64(_mm512_cvtepi64_epi8(pairs)) as u64
}

/// For sixteen triples of bytes from this place on, within two registers.
const fn triples(at: usize) -> V {
    let (mut out, mut i) = ([0; 16], 0);
    while i < 16 {
        out[i] = (at % 64 + 3 * i) as i32 * 0x010101 + 0x020100;
        i += 1;
    }
    from_i32(out)
}

/// Appends the values below q among the 56 triples of a block (Algorithm 14), while fewer than 256 stand.
#[inline(always)]
pub fn keep_below_q(block: [V; 3], out: &mut [i32; 272], mut count: usize) -> usize {
    let steps = [(0, 0, 0xffff), (0, 1, 0xffff), (1, 2, 0xffff), (2, 2, 0xff)];
    let from = const { [triples(0), triples(48), triples(96), triples(144)] };
    for (step, (low, next, live)) in steps.into_iter().enumerate() {
        if count < 256 {
            let values = _mm512_permutex2var_epi8(block[low], from[step], block[next]);
            let values = _mm512_and_si512(values, all(0x7fffff));
            let below = _mm512_mask_cmplt_epi32_mask(live, values, all(Q));
            out[count..count + 16].copy_from_slice(&to_i32(_mm512_maskz_compress_epi32(below, values)));
            count += below.count_ones() as usize;
        }
    }
    count
}

#[cfg(test)]
mod tests;
