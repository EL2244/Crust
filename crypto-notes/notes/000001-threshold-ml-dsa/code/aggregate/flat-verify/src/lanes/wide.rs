//! Arithmetic on eight elements of the challenge field at once, with AVX-512 instructions.
//! Vector l holds word l of each of the eight elements.
//! The fields K and E_4 are those of aggregate-proof-system.md, section 1, and the cubic field is in
//! moraine-flat.md, section 2. The build compiles this module only with every target feature that its
//! instructions use. Each unsafe block rests on that and on the memory that it names.
#![allow(unsafe_code, reason = "vector instructions")]
use super::BYTES;
use super::Lanes;
use super::Limbs;
use super::Table;
use crate::e::E;
use crate::e::each_word;
use alloc::vec::Vec;
use core::arch::x86_64::*;

/// Products, loads and stores in the cubic field of the registered form at category 1.
#[cfg(feature = "gf192")]
mod cubic;
#[cfg(feature = "gf192")]
use cubic::*;

/// One vector of eight 64-bit words.
type V = __m512i;

/// Eight field elements, with vector l holding word l of each.
#[derive(Clone, Copy)]
pub struct Wide([V; E::WORDS]);

/// The vector with x in each word.
#[inline(always)]
fn splat(x: u64) -> V {
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_set1_epi64(x as i64) }
}
/// The sum of two vectors in K, word by word.
#[inline(always)]
fn xor(a: V, b: V) -> V {
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_xor_si512(a, b) }
}
/// The sum of three vectors in K, word by word.
#[inline(always)]
fn xor3(a: V, b: V, c: V) -> V {
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
}
/// The 128-bit carry-less products of the even words (HALF = 0x00) or of the odd words (HALF = 0x11).
#[inline(always)]
fn clmul<const HALF: i32>(a: V, b: V) -> V {
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_clmulepi64_epi128::<HALF>(a, b) }
}
/// The count of carry-less products in one product of E_4.
#[cfg(not(feature = "gf192"))]
const PRODUCTS: usize = 9;
/// The nine operands of two levels of Karatsuba's method on the four words of an element.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn operands(a: Wide) -> [V; 9] {
    let [a, b, c, d] = a.0;
    let (s, t) = (xor(a, c), xor(b, d));
    [a, b, xor(a, b), c, d, xor(c, d), s, t, xor(s, t)]
}
/// Turns the nine products into seven values o, with c_i the coefficient of Y^i of the unreduced product.
/// Then o is (c0 + c4 + c5 + c6, c1 + c4, c2 + c5, c3 + c4 + c5, c4 + c5 + c6, c5 + c6, c6).
/// Word 0 of the reduced product is o_0, and word l above 0 is o_l + X o_(3 + l).
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn combine(p: &[V; 9]) -> [V; 7] {
    let w = xor(p[0], p[4]);
    let (v, x) = (xor3(w, p[2], p[3]), xor3(w, p[1], p[5]));
    let first = xor(x, p[7]);
    [first, xor(v, p[7]), xor(x, p[6]), xor3(v, p[8], p[6]), xor(first, p[0]), xor(p[5], p[3]), p[4]]
}
/// Multiplies each byte of a by a matrix over GF(2).
#[inline(always)]
fn affine(a: V, matrix: V) -> V {
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(a, matrix) }
}
/// Reduces low + more + X^64 high in K, word by word. X^64 equals 0x1b, so its product with a byte spans that byte
/// and the next. The part that leaves the top byte passes X^64 again and lands in byte 0.
#[inline(always)]
fn reduce_k(low: V, more: V, high: V) -> V {
    const STAYS: i64 =
        matrix([0x1b, 0x1b << 1, 0x1b << 2, 0x1b << 3, 0x1b << 4, 0x1b << 5, 0x1b << 6, 0x1b << 7]);
    const MOVES: i64 = matrix([0, 0, 0, 0, 0x1b >> 4, 0x1b >> 3, 0x1b >> 2, 0x1b >> 1]);
    let stays = splat(STAYS as u64);
    // SAFETY: the instructions touch registers only.
    let moved = unsafe {
        let moved = _mm512_rol_epi64::<8>(affine(high, splat(MOVES as u64)));
        _mm512_mask_gf2p8affine_epi64_epi8::<0>(moved, 0x0101_0101_0101_0101, moved, stays)
    };
    xor(xor3(low, more, affine(high, stays)), moved)
}
/// Splits the 128-bit values of the even and the odd words into their low words and their high words.
#[inline(always)]
fn split(even: V, odd: V) -> (V, V) {
    // SAFETY: the instructions touch registers only.
    unsafe { (_mm512_unpacklo_epi64(even, odd), _mm512_unpackhi_epi64(even, odd)) }
}
/// Reduces the values o of the even and the odd words, each of degree at most 126, to eight elements.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn finish(even: [V; 7], odd: [V; 7]) -> Wide {
    let mut out = even;
    for l in 0..4 {
        let (low, high) = split(even[l], odd[l]);
        out[l] = if l == 0 {
            reduce_k(low, splat(0), high)
        } else {
            let (a, b) = split(even[3 + l], odd[3 + l]);
            // X o_(3 + l) is a doubling of the low word, with its top bit shifted into the high word.
            // SAFETY: the instructions touch registers only.
            let (a, b) = unsafe { (_mm512_add_epi64(a, a), _mm512_shldi_epi64::<1>(b, a)) };
            reduce_k(low, a, xor(high, b))
        }
    }
    Wide([out[0], out[1], out[2], out[3]])
}
/// The matrix over GF(2) with these bytes as its columns, in the layout that the affine instruction reads.
const fn matrix(columns: [u64; 8]) -> i64 {
    let (mut m, mut k) = (0u64, 0);
    while k < 64 {
        m |= (columns[k % 8] >> (k / 8) & 1) << (8 * (7 - k / 8) + k % 8);
        k += 1
    }
    m as i64
}
/// Squares each word in K. Byte j of the square reads bits 4 j to 4 j + 3, which spread over it.
/// It also reads bits 30 + 4 j to 35 + 4 j from bit 32 on, which the image of X^64 brings down.
/// Byte 0 also reads bits 62 and 63, which pass X^64 twice.
#[inline(always)]
fn square_k(a: V) -> V {
    const LOW: i64 = matrix([0, 0, 0x1b, 0x5a, 1, 4, 0x10, 0x40]);
    const HIGH: i64 = matrix([0, 0, 1, 6, 0x1b, 0x6c, 0xb0, 0xc0]);
    // SAFETY: the instructions touch registers only.
    unsafe {
        // Each byte takes the eight bits from its offset on, which starts four bits below its own; byte 0 wraps.
        let low = _mm512_multishift_epi64_epi8(_mm512_set1_epi64(0x1814_100c_0804_003c), a);
        let high = _mm512_multishift_epi64_epi8(_mm512_set1_epi64(0x3834_302c_2824_201c), a);
        let low = _mm512_and_si512(low, _mm512_set1_epi64(0xf0f0_f0f0_f0f0_f0ff_u64 as i64));
        let high = _mm512_and_si512(high, _mm512_set1_epi64(!0x0f));
        xor(
            _mm512_gf2p8affine_epi64_epi8::<0>(low, _mm512_set1_epi64(LOW)),
            _mm512_gf2p8affine_epi64_epi8::<0>(high, _mm512_set1_epi64(HIGH)),
        )
    }
}
/// Multiplies each word by X in K.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn times_x(a: V) -> V {
    // SAFETY: the instructions touch registers only.
    unsafe {
        _mm512_ternarylogic_epi64::<0x78>(
            _mm512_add_epi64(a, a),
            _mm512_srai_epi64::<63>(a),
            _mm512_set1_epi64(0x1b),
        )
    }
}
/// Rearranges four vectors of two elements each into the layout by words.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn by_words(a: V, b: V, c: V, d: V) -> Wide {
    // SAFETY: the instructions touch registers only.
    unsafe {
        let i = _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13);
        let j = _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15);
        let (u0, u1) = (_mm512_permutex2var_epi64(a, i, b), _mm512_permutex2var_epi64(a, j, b));
        let (v0, v1) = (_mm512_permutex2var_epi64(c, i, d), _mm512_permutex2var_epi64(c, j, d));
        Wide([
            _mm512_shuffle_i64x2::<0x44>(u0, v0),
            _mm512_shuffle_i64x2::<0xee>(u0, v0),
            _mm512_shuffle_i64x2::<0x44>(u1, v1),
            _mm512_shuffle_i64x2::<0xee>(u1, v1),
        ])
    }
}
/// Loads two elements into one vector, a in the low half and b in the high half.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
fn two(a: &E, b: &E) -> V {
    // SAFETY: each load reads the four words of one element, which the reference keeps valid.
    unsafe {
        let low = _mm256_loadu_si256(a.0.as_ptr().cast());
        let high = _mm256_loadu_si256(b.0.as_ptr().cast());
        _mm512_inserti64x4::<1>(_mm512_castsi256_si512(low), high)
    }
}
/// The vector of these eight words.
#[inline(always)]
fn vector(a: &[u64; 8]) -> V {
    // SAFETY: both types are 64 bytes of plain integers.
    unsafe { core::mem::transmute(*a) }
}
/// The eight words of a vector.
#[inline(always)]
fn array(a: V) -> [u64; 8] {
    // SAFETY: both types are 64 bytes of plain integers.
    unsafe { core::mem::transmute(a) }
}
/// Transposes the bytes: byte k of word j takes byte j of word k.
#[inline(always)]
fn by_bytes(a: V) -> V {
    const FROM: [u64; 8] = {
        let (mut t, mut j) = ([0; 8], 0);
        while j < 8 {
            t[j] = 0x3830_2820_1810_0800 + 0x0101_0101_0101_0101 * j as u64;
            j += 1
        }
        t
    };
    // SAFETY: the instruction touches registers only.
    unsafe { _mm512_permutexvar_epi8(vector(&FROM), a) }
}
/// Word j takes byte j of all eight words, rearranged so that each byte holds one bit of each word.
/// Byte b of PICK names the bit that byte b holds, and the bit of word k stands at place 7 - k.
#[inline(always)]
fn by_bits<const PICK: u64>(a: V) -> V {
    affine(splat(PICK), by_bytes(a))
}
/// Transposes eight vectors: word k of vector j takes word j of vector k.
#[inline(always)]
fn transposed(a: [V; 8]) -> [V; 8] {
    let (low, high) = (by_halves([a[0], a[1], a[2], a[3]]), by_halves([a[4], a[5], a[6], a[7]]));
    // SAFETY: the instructions touch registers only.
    core::array::from_fn(|j| unsafe {
        if j < 4 {
            _mm512_shuffle_i64x2::<0x44>(low[j], high[j])
        } else {
            _mm512_shuffle_i64x2::<0xee>(low[j - 4], high[j - 4])
        }
    })
}
/// Transposes within each half of four vectors: word k of vector j takes word j of vector k.
#[inline(always)]
fn by_halves([a, b, c, d]: [V; 4]) -> [V; 4] {
    let ((ab0, ab1), (cd0, cd1)) = (split(a, b), split(c, d));
    let (i, j) = (vector(&[0, 1, 8, 9, 4, 5, 12, 13]), vector(&[2, 3, 10, 11, 6, 7, 14, 15]));
    // SAFETY: the instruction touches registers only.
    let pick = |x: V, i: V, y: V| unsafe { _mm512_permutex2var_epi64(x, i, y) };
    [pick(ab0, i, cd0), pick(ab1, i, cd1), pick(ab0, j, cd0), pick(ab1, j, cd1)]
}
impl Lanes for Wide {
    type Words = crate::words::Best;
    type Sum = [[V; PRODUCTS]; 2];
    type SumK = [[V; E::WORDS]; 2];
    #[inline(always)]
    fn splat(e: E) -> Self {
        Self(each_word!(|l| splat(e.0[l])))
    }
    #[cfg(feature = "gf192")]
    #[inline(always)]
    fn load(e: &[E; 8]) -> Self {
        load(e)
    }
    #[cfg(feature = "gf192")]
    #[inline(always)]
    fn store(self, to: &mut [E; 8]) {
        store(self, to)
    }
    #[cfg(feature = "gf192")]
    #[inline(always)]
    fn gather(table: &Table, index: &[u64; 8]) -> Self {
        Self::pick(index.map(|i| &table[(i >> 5) as usize % table.len()]))
    }
    #[cfg(feature = "gf192")]
    #[inline(always)]
    fn sq(self) -> Self {
        // With Y^3 = Y + 1, the square of a + b Y + c Y^2 is a^2 + c^2 Y + (b^2 + c^2) Y^2.
        let [a, b, c] = self.0.map(square_k);
        Self([a, c, xor(b, c)])
    }
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    fn load(e: &[E; 8]) -> Self {
        // SAFETY: both types are 256 bytes of plain integers.
        let [a, b, c, d]: [V; 4] = unsafe { core::mem::transmute(*e) };
        by_words(a, b, c, d)
    }
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    fn store(self, to: &mut [E; 8]) {
        let [a, b, c, d] = self.0;
        // SAFETY: the instructions touch registers only, and the change of type joins two kinds of 256 bytes of
        // plain integers.
        unsafe {
            let (u0, v0) = (_mm512_shuffle_i64x2::<0x44>(a, b), _mm512_shuffle_i64x2::<0xee>(a, b));
            let (u1, v1) = (_mm512_shuffle_i64x2::<0x44>(c, d), _mm512_shuffle_i64x2::<0xee>(c, d));
            let i = _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13);
            let j = _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15);
            *to = core::mem::transmute::<[V; 4], [E; 8]>([
                _mm512_permutex2var_epi64(u0, i, u1),
                _mm512_permutex2var_epi64(u0, j, u1),
                _mm512_permutex2var_epi64(v0, i, v1),
                _mm512_permutex2var_epi64(v0, j, v1),
            ])
        }
    }
    #[inline(always)]
    fn limbs(self) -> Limbs {
        // SAFETY: both types are 64 bytes of plain integers for each word of an element.
        unsafe { core::mem::transmute(self.0) }
    }
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    fn gather(table: &Table, index: &[u64; 8]) -> Self {
        // SAFETY: the mask leaves a multiple of 32 below the table's size in bytes, which is the offset of an entry.
        let at = |k: usize| unsafe {
            &*table.as_ptr().byte_add(index[k] as usize & (size_of::<Table>() - size_of::<E>()))
        };
        by_words(two(at(0), at(1)), two(at(2), at(3)), two(at(4), at(5)), two(at(6), at(7)))
    }
    #[inline(always)]
    fn pick(e: [&E; 8]) -> Self {
        by_words(two(e[0], e[1]), two(e[2], e[3]), two(e[4], e[5]), two(e[6], e[7]))
    }
    #[inline(always)]
    fn fetch(table: &Table, index: &[u64; 8]) {
        for at in index {
            let at = *at as usize / 4 * E::WORDS;
            // SAFETY: a prefetch reads no memory that the program sees, and it cannot fault at any address.
            unsafe { _mm_prefetch::<_MM_HINT_T0>(table.as_ptr().wrapping_byte_add(at).cast()) }
        }
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        let (a, b) = (self.0, o.0);
        Self(each_word!(|l| xor(a[l], b[l])))
    }
    #[cfg(not(feature = "gf192"))]
    #[inline(always)]
    fn sq(self) -> Self {
        // The squares of the four words stand at Y^0, Y^2, Y^4 and Y^6; the last two are reduced here.
        let [a, b, c, d] = self.0.map(square_k);
        let (u, xd) = (xor(c, d), times_x(d));
        Self([xor(a, u), xor(c, times_x(u)), xor(b, xd), xor(c, xd)])
    }
    #[inline(always)]
    fn empty_k() -> Self::SumK {
        [[splat(0); E::WORDS]; 2]
    }
    #[inline(always)]
    fn add_prod_k(sum: &mut Self::SumK, a: Self, k: &[u64; 8]) {
        let k = vector(k);
        let [even, odd] = sum;
        for ((even, odd), a) in even.iter_mut().zip(odd).zip(a.0) {
            *even = xor(*even, clmul::<0x00>(a, k));
            *odd = xor(*odd, clmul::<0x11>(a, k))
        }
    }
    #[inline(always)]
    fn reduce_k(sum: Self::SumK) -> Self {
        let word = |l: usize| {
            let (low, high) = split(sum[0][l], sum[1][l]);
            reduce_k(low, splat(0), high)
        };
        Self(each_word!(|l| word(l)))
    }
    #[inline(always)]
    fn sq_k(k: &[u64; 8]) -> [u64; 8] {
        array(square_k(vector(k)))
    }
    const BIT_SUMS_FROM: usize = 5;
    const SQUARES_UP_TO: usize = 32;
    fn bit_sums(values: &[Self], weights: &[Self]) -> [Self; BYTES] {
        // Each byte holds one bit of eight lanes. For values, byte i of vector l holds bit 64 l + i. For weights,
        // word o of a vector's BYTES is the matrix that adds byte o of the weights at the byte's set lanes.
        let values: Vec<[V; E::WORDS]> =
            values.iter().map(|x| x.0.map(by_bits::<0x8040_2010_0804_0201>)).collect();
        let weights: Vec<Limbs> =
            weights.iter().map(|x| x.0.map(|w| array(by_bits::<0x0102_0408_1020_4080>(w)))).collect();
        let mut out = [Self([splat(0); E::WORDS]); BYTES];
        for l in 0..E::WORDS {
            for pair in [0, 2] {
                let mut sums = [[splat(0); 8]; 2];
                for (v, w) in values.iter().zip(&weights) {
                    for (sums, w) in sums.iter_mut().zip(&w[pair..]) {
                        for (sum, w) in sums.iter_mut().zip(w) {
                            *sum = xor(*sum, affine(v[l], splat(*w)))
                        }
                    }
                }
                // Byte i of sums[h][o] is byte o of word pair + h of the sum for bit 64 l + i.
                for (h, sums) in sums.into_iter().enumerate().take(E::WORDS - pair) {
                    for (i, word) in transposed(sums).into_iter().enumerate() {
                        out[8 * l + i].0[pair + h] = by_bytes(word)
                    }
                }
            }
        }
        out
    }
    #[inline(always)]
    fn empty() -> Self::Sum {
        [[splat(0); PRODUCTS]; 2]
    }
    #[inline(always)]
    fn add_prod(sum: &mut Self::Sum, a: Self, b: Self) {
        let (a, b) = (operands(a), operands(b));
        for i in 0..PRODUCTS {
            sum[0][i] = xor(sum[0][i], clmul::<0x00>(a[i], b[i]));
            sum[1][i] = xor(sum[1][i], clmul::<0x11>(a[i], b[i]))
        }
    }
    #[inline(always)]
    fn reduce(sum: Self::Sum) -> Self {
        finish(combine(&sum[0]), combine(&sum[1]))
    }
}
