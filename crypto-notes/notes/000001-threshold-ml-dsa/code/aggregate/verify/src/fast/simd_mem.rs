//! Loads, stores and changes of layout between slots of four words and vectors of limbs.
use super::simd::*;
use super::*;

il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn splat<const D: usize>(e: E<D>) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = [zz(); D];
            for l in 0..D {
                r[l] = _mm512_set1_epi64(e.0[l] as i64)
            }
            E8(r)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn from_slice<const D: usize>(e: &[E<D>; 8]) -> E8<D> {
        // SAFETY: the instructions as # Safety says; each 512-bit load reads the local array w of eight
        // words, whole.
        unsafe {
            let mut r = [zz(); D];
            for l in 0..D {
                let w: [u64; 8] = core::array::from_fn(|i| e[i].0[l]);
                r[l] = _mm512_loadu_si512(w.as_ptr() as *const _)
            }
            E8(r)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn hsum<const D: usize>(a: E8<D>) -> E<D> {
        // SAFETY: the instructions as # Safety says; each 512-bit store writes the local array w of eight
        // words, whole.
        unsafe {
            let mut e = E::ZERO;
            for l in 0..D {
                let mut w = [0u64; 8];
                _mm512_storeu_si512(w.as_mut_ptr() as *mut _, a.0[l]);
                e.0[l] = w.iter().fold(0, |x, y| x ^ y)
            }
            e
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Words 4 i to 4 i + 3 after p are readable, at any alignment.
    pub(super) unsafe fn ldy(p: *const u64, i: u32) -> Y {
        // SAFETY: the instructions and the four words are the contract's, and the load takes any alignment.
        unsafe { _mm256_loadu_si256(p.add(4 * i as usize) as *const _) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Words 4 i to 4 i + 3 after p are writable, at any alignment.
    pub(super) unsafe fn sty(p: *mut u64, i: u32, v: Y) {
        // SAFETY: the instructions and the four words are the contract's, and the store takes any alignment.
        unsafe { _mm256_storeu_si256(p.add(4 * i as usize) as *mut _, v) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Eight words from p on are readable, at any alignment.
    pub(super) unsafe fn ldz(p: *const u64) -> Z {
        // SAFETY: the instructions and the eight words are the contract's, and the load takes any alignment.
        unsafe { _mm512_loadu_si512(p as *const _) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Eight words from p on are writable, at any alignment.
    pub(super) unsafe fn stz(p: *mut u64, v: Z) {
        // SAFETY: the instructions and the eight words are the contract's, and the store takes any alignment.
        unsafe { _mm512_storeu_si512(p as *mut _, v) }
    }
);
il!(
    /// Eight slots of four words as limbs.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn from_aos<const D: usize>(z: [Z; 4]) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let l = limbs_of(z);
            let mut r = [zz(); D];
            r.copy_from_slice(&l[..D]);
            E8(r)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn to_aos<const D: usize>(e: E8<D>) -> [Z; 4] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut l = [zz(); 4];
            l[..D].copy_from_slice(&e.0);
            slots_of(l)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Words 4 slot to 4 slot + 31 after p are writable, at any alignment.
    pub(super) unsafe fn put8<const D: usize>(p: *mut u64, slot: usize, e: E8<D>) {
        // SAFETY: the four stores cover the contract's 32 words.
        unsafe {
            let z = to_aos(e);
            for k in 0..4 {
                stz(p.add(4 * slot + 8 * k), z[k])
            }
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. Words 4 slot to 4 slot + 31 after p are readable, at any alignment.
    pub(super) unsafe fn get8<const D: usize>(p: *const u64, slot: usize) -> E8<D> {
        // SAFETY: the four loads cover the contract's 32 words.
        unsafe {
            let z = [
                ldz(p.add(4 * slot)),
                ldz(p.add(4 * slot + 8)),
                ldz(p.add(4 * slot + 16)),
                ldz(p.add(4 * slot + 24)),
            ];
            from_aos(z)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. For each index x of i, words 4 x to 4 x + 3 after p are readable, at any alignment.
    pub(super) unsafe fn pick8<const D: usize>(p: *const u64, i: &[u32; 8]) -> E8<D> {
        // SAFETY: each load reads the four words that the contract names for one index.
        unsafe {
            let mut z = [zz(); 4];
            for k in 0..4 {
                z[k] = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(ldy(p, i[2 * k])), ldy(p, i[2 * k + 1]))
            }
            from_aos(z)
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names. For each index x of at, words 4 x to 4 x + 3 after t are readable and writable, at any
    /// alignment.
    pub(super) unsafe fn add8<const D: usize>(t: *mut u64, at: &[u32; 8], v: E8<D>) {
        // SAFETY: each load and store touches the four words that the contract names for one index.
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
);
il!(
    /// Adds eight products into sums over all lanes.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kar_sum<const D: usize>(s: &mut [Z; 9], a: E8<D>, b: E8<D>) {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let (a, b) = (kar(a), kar(b));
            for i in 0..KN {
                let p = kmw(a[i], b[i]);
                s[i] = x3(s[i], p[0], p[1])
            }
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn kar_close<const D: usize>(s: [Z; 9]) -> [Z; D] {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut p = [[zz(); 2]; 9];
            for i in 0..9 {
                p[i] = [s[i], zz()]
            }
            let w = kar_end::<D>(p);
            let mut r = [zz(); D];
            for l in 0..D {
                r[l] = xr(w.0[l][0], w.0[l][1])
            }
            r
        }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn half(a: Z, b: Z) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe { xr(_mm512_shuffle_i64x2::<0x44>(a, b), _mm512_shuffle_i64x2::<0xee>(a, b)) }
    }
);
il!(
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn four<const D: usize>(w: &[[Z; D]; 8], l: usize, k: usize) -> Z {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let (s, t) = (half(w[k][l], w[k + 1][l]), half(w[k + 2][l], w[k + 3][l]));
            xr(_mm512_shuffle_i64x2::<0x88>(s, t), _mm512_shuffle_i64x2::<0xdd>(s, t))
        }
    }
);
il!(
    /// Eight sums, each spread over four lanes of 128 bits, as eight elements.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names.
    pub(super) unsafe fn fold8<const D: usize>(w: &[[Z; D]; 8]) -> E8<D> {
        // SAFETY: the contract allows these instructions, which touch registers alone.
        unsafe {
            let mut r = [zz(); D];
            for l in 0..D {
                r[l] = red_add([four(w, l, 0), four(w, l, 4)], zz())
            }
            E8(r)
        }
    }
);
il!(
    /// eq(r, i) for i below 8 n, block by block, before its last stop doublings.
    ///
    /// # Safety
    /// The processor executes the instructions that enabled! names. t is aligned for E8 and holds n.div_ceil(2^stop) + 1 writable blocks that nothing else
    /// uses during the call.
    pub(super) unsafe fn eq_upto<const D: usize>(r: &[E<D>], n: usize, t: *mut E8<D>, stop: usize) {
        // SAFETY: block 0 is written first, and each doubling reads blocks that the step before it wrote. The
        // last doubling has b = stop and writes no block past n.div_ceil(2^stop), which the contract's room
        // holds. r is read through checked slices.
        unsafe {
            const {
                assert!(
                    size_of::<E8<D>>() == D * size_of::<Line>() && align_of::<E8<D>>() <= align_of::<Line>()
                )
            }
            let lo = r.len().min(3);
            let mut low = [E::<D>::ZERO; 8];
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
            *t = from_slice(&low);
            for b in (stop..k).rev() {
                let (x, to) = (splat(r[lo + b]), n.div_ceil(1 << b));
                for j in (0..to.div_ceil(2)).rev() {
                    let v = *t.add(j);
                    let h = mul(v, x);
                    *t.add(2 * j + 1) = h;
                    *t.add(2 * j) = e_add(v, h)
                }
            }
        }
    }
);
