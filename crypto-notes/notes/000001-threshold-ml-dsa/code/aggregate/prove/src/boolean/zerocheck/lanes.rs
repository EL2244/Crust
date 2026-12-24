//! The words and byte planes of generic rows' factors on a batch of 64 slots, for the zerocheck of the
//! Boolean half. The Boolean half is in specs/aggregate-inner-proof.md, section 8. This file also reruns each
//! unit's Keccak rounds and builds the maps from byte planes to the challenge field. It also shares such work
//! among threads.
use crate::boolean::circuit::*;
use crate::boolean::field::ED;
use crate::boolean::keccak;
use crate::boolean::simd::*;
use crate::boolean::tail::Tail;
use crate::boolean::witness::sel8;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::Relaxed;
use rayon::prelude::*;

/// Eight byte planes of 64 words, in the order that `w2p` gives.
pub type Planes = [V; 8];
/// One word of each slot of a batch: vector `g` holds slots `8 g` to `8 g + 7`.
pub type Words = [V; 8];

/// A circuit, a witness of it and a tail of that witness, checked once for all passes of the zerocheck.
pub struct Slots<'a> {
    c: &'a Circuit,
    w: &'a Witness,
    t: &'a Tail,
    /// For each chunk of 16 generic rows, bit `j` is set if row `j` of the chunk has a nonzero factor.
    live: Vec<u16>,
}
impl<'a> Slots<'a> {
    /// `t` must be a tail of `w`. Panics unless `w` fits `c` in shape and has the slot count of `t`.
    /// The word reads of `Batch` rely on these two checks.
    pub(crate) fn new(c: &'a Circuit, w: &'a Witness, t: &'a Tail) -> Self {
        crate::boolean::shape::assert_witness_of(c, w);
        t.assert_of(w);
        let has = |r: &GenRow| ![&r.a1, &r.b1, &r.a2, &r.b2].into_iter().all(is_zero);
        let mask = |rows: &[GenRow]| rows.iter().enumerate().map(|(j, r)| (has(r) as u16) << j).sum();
        Slots { c, w, t, live: c.gen_rows.par_chunks(16).with_min_len(64).map(mask).collect() }
    }
    /// The circuit.
    pub fn circuit(&self) -> &'a Circuit {
        self.c
    }
    /// The tail of the witness.
    pub fn tail(&self) -> &'a Tail {
        self.t
    }
    /// The log2 of the count of slots: word `j` of all slots starts at `j 2^n` in the witness.
    pub fn n(&self) -> usize {
        self.w.n
    }
    /// For each chunk of 16 generic rows, bit `j` is set if row `j` of the chunk has a nonzero factor.
    /// A row whose four factors are all zero adds nothing, so the passes leave it out.
    pub fn live(&self) -> &[u16] {
        &self.live
    }
    /// The batch of slots `64 index` to `64 index + 63`. Panics unless these slots lie within the witness.
    pub fn batch(&self, index: usize) -> Batch<'_> {
        assert!(index < 1 << (self.w.n - 6));
        let km = crate::boolean::arr::from_fn(|g| sel8(self.w.active, 64 * index + 8 * g));
        let live = self.t.zero_from().saturating_sub(64 * index).div_ceil(8).min(8);
        Batch { s: self, index, at: self.w.data[64 * index..].as_ptr(), n: self.w.n, km, live }
    }
}
/// Slots `64 index` to `64 index + 63` of a witness. The groups of eight from `live` on lie in the zero tail.
pub struct Batch<'a> {
    s: &'a Slots<'a>,
    index: usize,
    /// Word 0 of the batch's first slot.
    at: *const u64,
    n: usize,
    /// The lanes that carry constants, one vector for each group of eight slots.
    km: Words,
    /// The count of groups of eight slots below the zero tail.
    live: usize,
}
impl Batch<'_> {
    /// The count of groups of eight slots below the zero tail.
    pub fn live(&self) -> usize {
        self.live
    }
    /// The lanes of group `g` that carry constants.
    pub fn carries(&self, g: usize) -> V {
        self.km[g]
    }
    /// Word `j` of each slot of the batch.
    ///
    /// # Safety
    /// `j` must be below the witness's count of words per slot, so that all 64 words read lie in its data.
    #[inline(always)]
    unsafe fn word(&self, j: usize) -> Words {
        // SAFETY: the contract keeps `j 2^n` plus the batch's 64 slots within the witness's data.
        crate::boolean::arr::from_fn(|g| unsafe { load(self.at.add((j << self.n) + 8 * g)) })
    }
    /// Evaluates expression `e` on each slot of the batch, with zero on the groups in the zero tail.
    ///
    /// # Safety
    /// Every word that `e` names must be below the witness's count of words per slot.
    #[inline(always)]
    unsafe fn expr(&self, e: &WordExpr) -> Words {
        let k = splat(e.konst);
        let mut a: Words = crate::boolean::arr::from_fn(|g| _mm512_and_si512(k, self.km[g]));
        for t in &e.terms {
            match *t {
                // Adds `x AND m` to `a`, with the mask turned as the word is.
                Term::Rot { word, mask, rot } => {
                    // SAFETY: e names the word.
                    let (x, m) = (unsafe { self.word(word as usize) }, splat(mask.rotate_left(rot as u32)));
                    for g in 0..8 {
                        let x = if rot == 0 { x[g] } else { _mm512_rolv_epi64(x[g], splat(rot as u64)) };
                        a[g] = _mm512_ternarylogic_epi64::<0x6A>(x, m, a[g]);
                    }
                }
                Term::Spread { word, bit, mask } => {
                    // SAFETY: e names the word.
                    let (x, b, m) = (unsafe { self.word(word as usize) }, splat(1 << bit), splat(mask));
                    for g in 0..8 {
                        a[g] = _mm512_mask_xor_epi64(a[g], _mm512_test_epi64_mask(x[g], b), a[g], m);
                    }
                }
            }
        }
        if self.live < 8 {
            a[self.live..].fill(zero());
        }
        a
    }
    /// Asks the caches for word `j` of each slot of the batch.
    #[inline(always)]
    fn fetch_word(&self, j: usize) {
        (0..8).for_each(|g| fetch(self.at.wrapping_add((j << self.n) + 8 * g)))
    }
    /// Asks the caches for the words of factor `k` of generic row `g + AHEAD`.
    /// It also asks for the terms of that factor in row `g + 2 AHEAD`, and for row `g + 3 AHEAD` itself.
    #[inline(always)]
    pub fn fetch(&self, g: usize, k: usize) {
        let rows = &self.s.c.gen_rows;
        fetch(rows.as_ptr().wrapping_add(g + 3 * AHEAD).cast::<V>().wrapping_add(k));
        if let Some(r) = rows.get(g + 2 * AHEAD) {
            (0..2).for_each(|i| fetch(factor(r, k).terms.as_ptr().cast::<V>().wrapping_add(i)))
        }
        for t in rows.get(g + AHEAD).map_or(&[][..], |r| &factor(r, k).terms) {
            let (Term::Rot { word, .. } | Term::Spread { word, .. }) = *t;
            self.fetch_word(word as usize)
        }
    }
    /// Factor `k` (`a1`, `b1`, `a2`, `b2`) of generic row `g` on each slot of the batch.
    #[inline(always)]
    pub fn factor(&self, g: usize, k: usize) -> Words {
        // SAFETY: `Slots::new` checked that the witness fits the circuit, so this row's words lie in the
        // witness.
        unsafe { self.expr(factor(&self.s.c.gen_rows[g], k)) }
    }
}
/// How many generic rows ahead `Batch::fetch` asks the caches for words.
const AHEAD: usize = 3;
/// Asks the caches for the line at `p`.
#[inline(always)]
fn fetch<T>(p: *const T) {
    // SAFETY: a prefetch reads no memory and cannot fault, whatever `p` is.
    #[allow(unused_unsafe)]
    unsafe {
        _mm_prefetch::<_MM_HINT_T1>(p as *const i8)
    }
}
/// Factor `k` of a generic row, in the order `a1`, `b1`, `a2`, `b2`.
#[inline(always)]
pub fn factor(r: &GenRow, k: usize) -> &WordExpr {
    [&r.a1, &r.b1, &r.a2, &r.b2][k]
}
/// The Keccak states of a batch's 64 slots, recomputed from each unit's inputs rather than read from the
/// witness.
#[repr(C, align(64))]
pub struct Runner {
    /// The state of each group of eight slots.
    st: [[V; 25]; 8],
    /// The batch, unit and round whose start `st` holds, if any.
    at: Option<(usize, usize, usize)>,
}
/// The 25 lanes that enter chi, for each group of eight slots.
pub type Tmp = [[V; 25]; 8];
impl Runner {
    /// A runner that holds no state yet, boxed for its size.
    pub fn new() -> Box<Runner> {
        Box::new(Runner { st: [[zero(); 25]; 8], at: None })
    }
    /// The state before `round` of `unit` on batch `b`, which the caller must advance by that round. The
    /// runner recomputes it from the unit's inputs unless it holds that state already. Panics if `round` is
    /// too large.
    #[inline(always)]
    pub fn state(&mut self, b: &Batch, unit: usize, round: usize) -> &mut [[V; 25]; 8] {
        let (c, w) = (b.s.c, b.s.w);
        let u = &c.units[unit];
        assert!(round < u.rc.len());
        if self.at != Some((b.index, unit, round)) {
            for l in 0..25 {
                // SAFETY: the input is one of the circuit's expressions, whose words lie in the witness.
                let mut x = unsafe { b.expr(&u.input[l]) };
                if let Some(by) = w.by_slot.column((unit, l)) {
                    for (g, by) in by[64 * b.index..][..64].as_chunks::<8>().0.iter().enumerate() {
                        // SAFETY: the chunk holds eight words, one vector.
                        x[g] = xor(x[g], _mm512_and_si512(unsafe { load(by.as_ptr()) }, b.km[g]));
                    }
                }
                for g in 0..8 {
                    self.st[g][l] = x[g];
                }
            }
            let mut unused = [zero(); 25];
            for (rc, g) in u.rc[..round].iter().flat_map(|rc| (0..b.live).map(move |g| (splat(*rc), g))) {
                advance(&mut self.st[g], &mut unused, _mm512_and_si512(rc, b.km[g]))
            }
        }
        // During this unit's last five rounds, ask the caches for the next unit's inputs, five lanes a round.
        if let Some(next) = c.units.get(unit + 1).filter(|_| round + 5 >= u.rc.len()) {
            let part = next.input.chunks(5).nth(u.rc.len() - 1 - round).unwrap();
            for Term::Rot { word, .. } | Term::Spread { word, .. } in part.iter().flat_map(|e| &e.terms) {
                b.fetch_word(*word as usize)
            }
        }
        self.at = Some((b.index, unit, round + 1));
        &mut self.st
    }
    /// Writes to `tmp` the lanes that enter chi in `round`, and advances the state by that round.
    #[inline(always)]
    pub fn step(&mut self, b: &Batch, unit: usize, round: usize, tmp: &mut Tmp) {
        let rc = splat(b.s.c.units[unit].rc[round]);
        let st = self.state(b, unit, round);
        for g in 0..b.live {
            advance(&mut st[g], &mut tmp[g], _mm512_and_si512(rc, b.km[g]))
        }
        // Groups in the zero tail stay zero.
        tmp[b.live..].fill([zero(); 25]);
    }
}
/// Calls `work(state, line, item, first)` once for each item below `items` of each line below `lines`. A
/// thread stays on one line while it has items, then calls `leave(state, line)` and goes to the next line. So
/// the sums that a state keeps for one line change hands only a few times, and uneven items still spread
/// evenly. `first` marks the first item that a thread takes after it comes to a line.
pub fn teams<S>(
    lines: usize,
    items: usize,
    init: impl Fn() -> S + Sync,
    work: impl Fn(&mut S, usize, usize, bool) + Sync,
    leave: impl Fn(&mut S, usize) + Sync,
) {
    let next: Vec<AtomicUsize> = (0..lines).map(|_| AtomicUsize::new(0)).collect();
    let threads = rayon::current_num_threads().min(lines * items);
    (0..threads).into_par_iter().with_max_len(1).for_each(|k| {
        let mut state = None;
        for line in (0..lines).map(|d| (k * lines / threads + d) % lines) {
            let take = || Some(next[line].fetch_add(1, Relaxed)).filter(|i| *i < items);
            let mut first = true;
            while let Some(item) = take() {
                work(state.get_or_insert_with(&init), line, item, first);
                first = false;
            }
            if let Some(s) = state.as_mut().filter(|_| !first) {
                leave(s, line);
            }
        }
    });
}
/// For limb `l`, byte `s` of a word and byte `q` of the limb: the bit matrix of a map from words to the
/// field.
pub type Mats = [[[u64; 8]; 8]; ED];
/// The byte shuffle that `matrices` applies to each limb of a weight.
const REV: [u8; 64] = {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = ((7 - (i & 7)) * 8 + (i >> 3)) as u8;
        i += 1;
    }
    t
};
/// Fills `out` with the matrices of the map that sends a word to the sum of lane `b` of `weight(s)`.
/// The sum runs over the set bits `8 s + b` of the word.
#[inline(always)]
pub fn matrices(weight: impl Fn(usize) -> E8, out: &mut Mats) {
    // SAFETY: `REV` has 64 bytes, and each `out[l][s]` holds eight words.
    unsafe {
        let rev = _mm512_loadu_si512(REV.as_ptr() as *const _);
        for s in 0..8 {
            let w = weight(s);
            for l in 0..ED {
                let bytes = _mm512_permutexvar_epi8(rev, w.0[l]);
                store(
                    out[l][s].as_mut_ptr(),
                    _mm512_gf2p8affine_epi64_epi8::<0>(splat(0x0102040810204080), bytes),
                );
            }
        }
    }
}
/// Adds limb `l` of the maps `m + b` on the planes at `d + b ds` to `a`, for each `b` below `nb`.
///
/// # Safety
/// For each `b` below `nb`, the `Planes` at `d + b ds`, with the stride counted in `Planes`, must be
/// readable. They must be aligned to 64 bytes. The `Mats` at `m + b` must be readable and aligned, and `l`
/// must be below `ED`.
#[inline(always)]
pub unsafe fn lane(
    mut a: Planes,
    d: *const Planes,
    ds: usize,
    m: *const Mats,
    nb: usize,
    l: usize,
) -> Planes {
    for b in 0..nb {
        // SAFETY: b is below nb.
        let (d, m) = unsafe { (*d.add(b * ds), &(*m.add(b))[l]) };
        for q in 0..8 {
            let f = |s: usize| affine(d[s], m[s][q]);
            a[q] = xor3(xor3(xor3(xor3(a[q], f(0), f(1)), f(2), f(3)), f(4), f(5)), f(6), f(7));
        }
    }
    a
}
/// Whether expression `e` is the constant zero with no terms.
#[inline(always)]
pub fn is_zero(e: &WordExpr) -> bool {
    e.terms.is_empty() && e.konst == 0
}
/// Superset sums over the three bits of the plane index. The map is its own inverse.
#[inline(always)]
pub fn mobius(a: Planes) -> Planes {
    let (f3, f5, f6) = (xor(a[3], a[7]), xor(a[5], a[7]), xor(a[6], a[7]));
    let f1 = xor3(a[1], f3, a[5]);
    [xor3(xor3(a[0], f1, a[2]), a[4], a[6]), f1, xor3(a[2], f3, a[6]), f3, xor3(a[4], f5, a[6]), f5, f6, a[7]]
}
/// One Keccak round in place on eight slots' lanes: writes the lanes that enter chi to `out`, and adds `rc`
/// to lane 0.
#[inline(never)]
fn advance(s: &mut [V; 25], out: &mut [V; 25], rc: V) {
    let b = keccak::linear8(s);
    for y in 0..5 {
        for x in 0..5 {
            out[5 * y + x] = b[5 * y + x];
            s[5 * y + x] = _mm512_ternarylogic_epi64::<0xD2>(
                b[5 * y + x],
                b[5 * y + (x + 1) % 5],
                b[5 * y + (x + 2) % 5],
            );
        }
    }
    s[0] = xor(s[0], rc);
}
/// Joins each listed pair of vectors by the low and the high unpack, in turn.
macro_rules! zip { ($lo:ident, $hi:ident, $v:ident, $( ($a:literal, $b:literal) ),*) => { [$( $lo($v[$a], $v[$b]), $hi($v[$a], $v[$b]) ),*] } }
/// Turns 64 words, one vector for each group of eight, into eight byte planes. `p2w` undoes it.
#[inline(always)]
pub fn w2p(x: [V; 8]) -> Planes {
    use _mm512_unpackhi_epi8 as h;
    use _mm512_unpacklo_epi8 as l;
    let a = zip!(l, h, x, (0, 4), (1, 5), (2, 6), (3, 7));
    let b = zip!(l, h, a, (0, 4), (1, 5), (2, 6), (3, 7));
    let c = zip!(l, h, b, (0, 4), (1, 5), (2, 6), (3, 7));

    zip!(l, h, c, (0, 4), (1, 5), (2, 6), (3, 7))
}
/// Turns eight byte planes back into 64 words, undoing `w2p`.
#[inline(always)]
pub fn p2w(p: Planes) -> [V; 8] {
    let a = zip!(_mm512_unpacklo_epi8, _mm512_unpackhi_epi8, p, (0, 1), (2, 3), (4, 5), (6, 7));
    let b = zip!(_mm512_unpacklo_epi16, _mm512_unpackhi_epi16, a, (0, 2), (1, 3), (4, 6), (5, 7));

    zip!(_mm512_unpacklo_epi32, _mm512_unpackhi_epi32, b, (0, 4), (1, 5), (2, 6), (3, 7))
}
