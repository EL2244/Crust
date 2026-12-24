use super::*;

/// Loads slot i: the four words at p + 4 i.
///
/// # Safety
/// p + 4 i to p + 4 i + 4 lies inside one buffer.
#[inline(always)]
pub(super) unsafe fn ldy(p: *const u64, i: u32) -> Y {
    // SAFETY: the caller's duty (# Safety above); the load is unaligned.
    unsafe { _mm256_loadu_si256(p.add(4 * i as usize) as *const _) }
}
/// Stores slot i.
///
/// # Safety
/// As for ldy, for writes.
#[inline(always)]
pub(super) unsafe fn sty(p: *mut u64, i: u32, v: Y) {
    // SAFETY: the caller's duty (# Safety above); the store is unaligned.
    unsafe { _mm256_storeu_si256(p.add(4 * i as usize) as *mut _, v) }
}
/// Loads the eight words at p.
///
/// # Safety
/// p to p + 8 lies inside one buffer.
#[inline(always)]
pub(super) unsafe fn ldz(p: *const u64) -> Z {
    // SAFETY: the caller's duty (# Safety above).
    unsafe { _mm512_loadu_si512(p as *const _) }
}
/// Stores eight words at p.
///
/// # Safety
/// As for ldz, for writes.
#[inline(always)]
pub(super) unsafe fn stz(p: *mut u64, v: Z) {
    // SAFETY: the caller's duty (# Safety above).
    unsafe { _mm512_storeu_si512(p as *mut _, v) }
}
/// Eight elements from eight slots of four words (two slots to a vector), as limbs.
#[inline(always)]
pub(crate) fn from_aos(z: [Z; 4]) -> E8 {
    let (i0, i1) =
        (_mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13), _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15));
    let (t0, t1) = (_mm512_permutex2var_epi64(z[0], i0, z[1]), _mm512_permutex2var_epi64(z[2], i0, z[3]));
    let (u0, u1) = (_mm512_permutex2var_epi64(z[0], i1, z[1]), _mm512_permutex2var_epi64(z[2], i1, z[3]));
    let l = [
        _mm512_shuffle_i64x2::<0x44>(t0, t1),
        _mm512_shuffle_i64x2::<0xee>(t0, t1),
        _mm512_shuffle_i64x2::<0x44>(u0, u1),
        _mm512_shuffle_i64x2::<0xee>(u0, u1),
    ];
    E8(crate::outer::arr::from_fn(|i| K8(l[i])))
}
/// Eight elements as eight slots of four words, two slots to a vector; the inverse of from_aos.
#[inline(always)]
pub(crate) fn to_aos(e: E8) -> [Z; 4] {
    let l: [Z; 4] = crate::outer::arr::from_fn(|i| if i < ED { e.0[i].0 } else { _mm512_setzero_si512() });
    let (i0, i1) =
        (_mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13), _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15));
    let (t0, t1) = (_mm512_shuffle_i64x2::<0x44>(l[0], l[1]), _mm512_shuffle_i64x2::<0xee>(l[0], l[1]));
    let (u0, u1) = (_mm512_shuffle_i64x2::<0x44>(l[2], l[3]), _mm512_shuffle_i64x2::<0xee>(l[2], l[3]));
    [
        _mm512_permutex2var_epi64(t0, i0, u0),
        _mm512_permutex2var_epi64(t0, i1, u0),
        _mm512_permutex2var_epi64(t1, i0, u1),
        _mm512_permutex2var_epi64(t1, i1, u1),
    ]
}
/// Writes eight elements at eight consecutive slots from slot.
///
/// # Safety
/// p + 4 slot to p + 4 slot + 32 lies inside one buffer.
#[inline(always)]
pub(super) unsafe fn put8(p: *mut u64, slot: usize, e: E8) {
    // SAFETY: the caller's duty (# Safety above).
    unsafe {
        let z = to_aos(e);
        for k in 0..4 {
            stz(p.add(4 * slot + 8 * k), z[k])
        }
    }
}
/// Reads eight elements at eight consecutive slots from slot.
///
/// # Safety
/// As for put8, for reads.
#[inline(always)]
pub(super) unsafe fn get8(p: *const u64, slot: usize) -> E8 {
    // SAFETY: the caller's duty (# Safety above).
    unsafe { from_aos(crate::outer::arr::from_fn(|k| ldz(p.add(4 * slot + 8 * k)))) }
}
/// Eight elements from the slots i of p.
///
/// # Safety
/// Each slot p + 4 `i[j]` to p + 4 `i[j]` + 4 lies inside one buffer.
#[inline(always)]
pub(crate) unsafe fn pick8(p: *const u64, i: &[u32; 8]) -> E8 {
    // SAFETY: the caller's duty (# Safety above).
    unsafe {
        from_aos(crate::outer::arr::from_fn(|k| {
            _mm512_inserti64x4::<1>(_mm512_castsi256_si512(ldy(p, i[2 * k])), ldy(p, i[2 * k + 1]))
        }))
    }
}
/// a + b + c in K: the XOR of three vectors.
#[inline(always)]
pub(super) fn x3(a: Z, b: Z, c: Z) -> Z {
    _mm512_ternarylogic_epi64::<0x96>(a, b, c)
}
/// Adds the eight products a b into sums over all lanes, one vector for each product of Karatsuba's form.
#[inline(always)]
pub(super) fn kar_sum(s: &mut [Z; KAR], a: E8, b: E8) {
    let (a, b) = (a.kar(), b.kar());
    for i in 0..KAR {
        let p = a[i].mul_wide(b[i]);
        s[i] = x3(s[i], p.0, p.1)
    }
}
/// The limbs of the sums that kar_sum made, each still spread over the lanes.
#[inline(always)]
pub(super) fn kar_close(s: [Z; KAR]) -> [Z; ED] {
    let w = E8::kar_end(crate::outer::arr::from_fn(|i| K8W(s[i], _mm512_setzero_si512())));
    crate::outer::arr::from_fn(|l| _mm512_xor_si512(w.0[l].0, w.0[l].1))
}
/// Eight sums, each spread over four 128-bit lanes, as eight elements; sum k lands in lane lane_of(k).
#[inline(always)]
pub(super) fn fold8(w: &[[Z; ED]; 8]) -> E8 {
    let half =
        |a: Z, b: Z| _mm512_xor_si512(_mm512_shuffle_i64x2::<0x44>(a, b), _mm512_shuffle_i64x2::<0xee>(a, b));
    let four = |l: usize, k: usize| {
        let (s, t) = (half(w[k][l], w[k + 1][l]), half(w[k + 2][l], w[k + 3][l]));
        _mm512_xor_si512(_mm512_shuffle_i64x2::<0x88>(s, t), _mm512_shuffle_i64x2::<0xdd>(s, t))
    };
    E8(crate::outer::arr::from_fn(|l| K8W(four(l, 0), four(l, 4)).reduce()))
}
/// The lane in which fold8 puts sum k.
pub(super) fn lane_of(k: usize) -> usize {
    (k & !7) + 2 * (k & 3) + (k >> 2 & 1)
}
/// eq(r, i) for i < 8 n, written block by block into t.
///
/// # Safety
/// t is valid for writes of one block when n <= 1, and of n + n % 2 blocks otherwise: for an odd n above 1
/// the last doubling also writes block n. It panics, without writing out of bounds, if r has too few
/// coordinates.
#[inline(always)]
pub(crate) unsafe fn eq_blocks(r: &[E], n: usize, t: *mut E8) {
    // SAFETY: the caller's duty (# Safety above).
    unsafe { eq_upto(r, n, t, 0) }
}
/// The table of eq_blocks before its last stop doublings: block j then stands for the blocks from j 2^stop
/// on.
///
/// # Safety
/// As for eq_blocks.
#[inline(always)]
pub(super) unsafe fn eq_upto(r: &[E], n: usize, t: *mut E8, stop: usize) {
    // SAFETY: the caller's duty (# Safety above): each doubling writes blocks below n + n % 2.
    unsafe {
        let lo = r.len().min(3);
        let mut low = [E::ZERO; 8];
        low[0] = E::ONE;
        let k = n.next_power_of_two().trailing_zeros() as usize;
        for &x in &r[lo + k..] {
            low[0] *= E::ONE + x
        }
        for (b, &x) in r[..lo].iter().enumerate() {
            for i in 0..1 << b {
                let h = low[i] * x;
                low[i + (1 << b)] = h;
                low[i] += h
            }
        }
        *t = E8::from_slice(&low);
        for b in (stop..k).rev() {
            let (x, to) = (E8::splat(r[lo + b]), n.div_ceil(1 << b));
            for j in (0..to.div_ceil(2)).rev() {
                let v = *t.add(j);
                let h = v * x;
                *t.add(2 * j + 1) = h;
                *t.add(2 * j) = v + h
            }
        }
    }
}

/// Adds eight elements to the slots at of t.
///
/// # Safety
/// Each slot t + 4 `at[j]` to t + 4 `at[j]` + 4 lies inside one buffer.
#[inline(always)]
pub(super) unsafe fn add8(t: *mut u64, at: &[u32; 8], v: E8) {
    // SAFETY: the caller's duty (# Safety above).
    unsafe {
        let z = to_aos(v);
        for k in 0..4 {
            sty(t, at[2 * k], _mm256_xor_si256(ldy(t, at[2 * k]), _mm512_castsi512_si256(z[k])));
            sty(
                t,
                at[2 * k + 1],
                _mm256_xor_si256(ldy(t, at[2 * k + 1]), _mm512_extracti64x4_epi64::<1>(z[k])),
            );
        }
    }
}
