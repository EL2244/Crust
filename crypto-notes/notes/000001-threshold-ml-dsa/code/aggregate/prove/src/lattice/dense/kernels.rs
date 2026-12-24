//! Products in E on eight lanes, and the tables of the products over the bits of a nibble and of a byte, from
//! which the low levels of a tree over bits are read.

use super::*;

/// a + b + c.
#[inline(always)]
pub(super) fn add3(a: E8, b: E8, c: E8) -> E8 {
    E8(crate::boolean::arr::from_fn(|l| xor3(a.0[l], b.0[l], c.0[l])))
}
/// The element one in every lane.
#[inline(always)]
pub(super) fn one8() -> E8 {
    E8::splat(E::ONE)
}
/// The 16 products of a nibble's leaves over the subsets of its bits: entries 0..8 and 8..16, one lane each.
#[derive(Copy, Clone)]
#[repr(C, align(64))]
pub struct Tab(pub(super) [E8; 2]);
impl Tab {
    /// The tables of eight nibbles from their 32 leaves.
    ///
    /// # Safety
    /// g holds the 32 leaves of the eight nibbles, four each, and out has room for eight tables, which no
    /// other thread touches.
    pub(super) unsafe fn eight(g: &[E], out: *mut Tab) {
        // SAFETY: as the caller promises.
        unsafe {
            let [a, b, c, d] = crate::lattice::bottom::load_g(g, 0);
            let ab = mul(a, b);
            let lo = [one8(), a, b, ab, c, mul(a, c), mul(b, c), mul(ab, c)];
            let mut hi = [d; 8];
            for k in 1..8 {
                hi[k] = mul(lo[k], d)
            }
            for (h, t) in [lo, hi].iter().enumerate() {
                for l in 0..ED {
                    let r = transpose8x8_q(crate::boolean::arr::from_fn(|k| t[k].0[l]));
                    for s in 0..8 {
                        (*out.add(s)).0[h].0[l] = r[s]
                    }
                }
            }
        }
    }
    /// The table with every entry times e.
    #[inline(always)]
    pub(super) fn scale(&self, e: E) -> Tab {
        let s = E8::splat(e);
        Tab([mul(self.0[0], s), mul(self.0[1], s)])
    }
    /// In each lane, the entry at the low four bits of that lane of i.
    #[inline(always)]
    pub(super) fn get(&self, i: V) -> E8 {
        let f = |l: usize| _mm512_permutex2var_epi64(self.0[0].0[l], i, self.0[1].0[l]);
        E8(crate::boolean::arr::from_fn(f))
    }
}
/// The product of the two lowest nibble nodes of w: the table at t takes the low nibble and the one after it
/// the next.
///
/// # Safety
/// t and t + 1 are readable tables.
#[inline(always)]
pub(super) unsafe fn pair(t: *const Tab, w: V) -> E8 {
    // SAFETY: as the caller promises.
    unsafe { mul((*t).get(w), (*t.add(1)).get(_mm512_srli_epi64::<4>(w))) }
}
/// The 256 products of a byte's leaves over the subsets of its bits, four words an entry.
#[derive(Copy, Clone)]
#[repr(C, align(64))]
pub(super) struct BTab(pub(super) [[u64; 4]; 256]);
/// One entry of a byte table.
pub(super) type Y = __m256i;
impl BTab {
    /// Writes the entries of the table of a byte whose low nibble has the table lo and high nibble the table
    /// hi: the entries whose index has only bits of live | 7, and no other.
    ///
    /// # Safety
    /// out is aligned to 32 bytes and writable up to entry live | 7, by this thread alone.
    pub(super) unsafe fn fill(out: *mut BTab, lo: &Tab, hi: &Tab, live: u8) {
        // SAFETY: each store lies in an entry whose index has only bits of live | 7, as the caller allows.
        unsafe {
            let (h, o) = (hi as *const Tab as *const u64, out as *mut u64);
            let (i, j) =
                (_mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15));
            for k in (0..16).filter(|k| k & !(live as usize >> 4) == 0) {
                let s =
                    E8(crate::boolean::arr::from_fn(|l| splat(*h.add(8 * (ED * (k >> 3) + l) + (k & 7)))));
                for t in 0..1 + (live as usize >> 3 & 1) {
                    let e = mul(lo.0[t], s).0;
                    let top = if ED == 4 { e[ED - 1] } else { zero() };
                    let (a, b, c, d) = (
                        _mm512_unpacklo_epi64(e[0], e[1]),
                        _mm512_unpackhi_epi64(e[0], e[1]),
                        _mm512_unpacklo_epi64(e[2], top),
                        _mm512_unpackhi_epi64(e[2], top),
                    );
                    let o = o.add(64 * k + 32 * t);
                    for (n, x) in [i, j].into_iter().enumerate() {
                        let (p, q) = (_mm512_permutex2var_epi64(a, x, c), _mm512_permutex2var_epi64(b, x, d));
                        store(o.add(16 * n), _mm512_shuffle_i64x2::<0x44>(p, q));
                        store(o.add(16 * n + 8), _mm512_shuffle_i64x2::<0xee>(p, q));
                    }
                }
            }
        }
    }
}
/// Eight entries, two to a vector, in the limb-sliced form of E8.
///
/// # Safety
/// The target has the vector features of crate::boolean::simd.
#[inline(always)]
pub(super) unsafe fn slice(z: [V; 4]) -> E8 {
    let i = _mm512_setr_epi64(0, 4, 8, 12, 1, 5, 9, 13);
    let (a, b) = (_mm512_permutex2var_epi64(z[0], i, z[1]), _mm512_permutex2var_epi64(z[2], i, z[3]));
    let mut o = [zero(); ED];
    o[0] = _mm512_shuffle_i64x2::<0x44>(a, b);
    o[1] = _mm512_shuffle_i64x2::<0xee>(a, b);
    if ED == 3 {
        let j = _mm512_setr_epi64(2, 6, 10, 14, 2, 6, 10, 14);
        o[2] = _mm512_mask_blend_epi64(
            0xf0,
            _mm512_permutex2var_epi64(z[0], j, z[1]),
            _mm512_permutex2var_epi64(z[2], j, z[3]),
        )
    } else {
        let j = _mm512_setr_epi64(2, 6, 10, 14, 3, 7, 11, 15);
        let (c, d) = (_mm512_permutex2var_epi64(z[0], j, z[1]), _mm512_permutex2var_epi64(z[2], j, z[3]));
        o[2] = _mm512_shuffle_i64x2::<0x44>(c, d);
        o[ED - 1] = _mm512_shuffle_i64x2::<0xee>(c, d)
    }
    E8(o)
}
/// The sum over n of the entries of t[n] at the offsets ix[n][0], ix[n][4], and so on, one for each of eight
/// rows.
///
/// # Safety
/// Each ix[n] can be read up to index 28, each t[n] is aligned to 32 bytes, and each offset is that of a
/// written entry of its table, so a multiple of 32.
#[inline(always)]
pub(super) unsafe fn look<const N: usize>(t: [*const BTab; N], ix: [*const u16; N]) -> E8 {
    /// The sum for row r.
    ///
    /// # Safety
    /// As look's, for a row below eight.
    #[inline(always)]
    pub(super) unsafe fn row<const N: usize>(t: &[*const BTab; N], ix: &[*const u16; N], r: usize) -> Y {
        // SAFETY: as the caller promises.
        unsafe {
            let at = |n: usize| _mm256_load_si256(t[n].byte_add(*ix[n].add(4 * r) as usize) as *const Y);
            let mut y = if N.is_multiple_of(2) { _mm256_xor_si256(at(0), at(1)) } else { at(0) };
            for n in (2 - N % 2..N).step_by(2) {
                y = _mm256_ternarylogic_epi64::<0x96>(y, at(n), at(n + 1))
            }
            y
        }
    }
    // SAFETY: the rows are below eight, and look's caller promises the rest.
    unsafe {
        slice(crate::boolean::arr::from_fn(|i| {
            _mm512_inserti64x4::<1>(_mm512_castsi256_si512(row(&t, &ix, 2 * i)), row(&t, &ix, 2 * i + 1))
        }))
    }
}
/// The offsets of the entries for the bytes of x, as look reads them: 32 times a byte, in 16 bits, for the
/// even bytes and for the odd ones. Only the bits of live count.
#[inline(always)]
pub(super) fn offsets(x: V, live: u64) -> [V; 2] {
    let m = 0x1fe0_1fe0_1fe0_1fe0;
    [
        _mm512_and_si512(_mm512_slli_epi64::<5>(x), splat(live << 5 & m)),
        _mm512_and_si512(_mm512_srli_epi64::<3>(x), splat(live >> 3 & m)),
    ]
}
// The room for byte tables that each thread keeps between calls.
thread_local! { static BT: core::cell::RefCell<Option<Buf<V>>> = const { core::cell::RefCell::new(None) }; }
/// Calls f with room for n byte tables, kept by the thread, which starts at a boundary of 2 MiB so that one
/// huge page holds 256 tables.
pub(super) fn with_tabs<R>(n: usize, f: impl FnOnce(*mut BTab) -> R) -> R {
    let b = BT
        .take()
        .filter(|b| b.len() >= 128 * (n + 256))
        .unwrap_or_else(|| Buf::zeroed(128 * (n.next_multiple_of(256) + 256)));
    // Buf::ptr is writable, and it is moved to the boundary with its provenance kept; a pointer from the
    // slice would be read-only.
    let p = b.ptr();
    let r = f(p.with_addr(p.addr().next_multiple_of(2 << 20)) as *mut BTab);
    BT.set(Some(b));
    r
}
/// The lane sums of eight vectors.
#[inline(always)]
pub(super) fn hsum8(a: [E8; 8]) -> [E; 8] {
    let f =
        |l: usize| transpose8x8_q(crate::boolean::arr::from_fn(|k| a[k].0[l])).into_iter().fold(zero(), xor);
    E8(crate::boolean::arr::from_fn(f)).to_array()
}
/// The eq table of r in row vectors: lane l of vector v holds eq(r, 8 v + l).
pub(super) fn eq8(r: &[E]) -> Vec<E8> {
    let mut t = vec![E8::from_slice(&eq_table(&r[..3]))];
    for v in &r[3..] {
        let s = E8::splat(*v);
        for x in 0..t.len() {
            let h = mul(t[x], s);
            t.push(h);
            t[x] = t[x].add(h);
        }
    }
    t
}
/// The sum of the tasks' eight values, place by place.
pub(super) fn sum8(v: Vec<[E; 8]>) -> [E; 8] {
    crate::boolean::arr::from_fn(|k| v.iter().map(|b| b[k]).sum())
}
