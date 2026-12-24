//! The additive NTT on byte planes, which encodes rows for the code of specs/aggregate-proof-system.md,
//! section 4. A row of up to 64 columns is eight vectors: vector s holds byte s, in the tower basis, of each
//! column's word. The columns of a row share each twiddle, so a product by a twiddle is a few 8x8 bit
//! matrices on whole vectors. No layer moves bytes inside a vector.
use crate::boolean::arr::from_fn;
use crate::boolean::field::*;
use crate::boolean::simd::*;
use core::ops::Range;
use rayon::prelude::*;
use std::sync::LazyLock;

/// The nine matrices of a product by `t = t0 + t1 z2` in GF(2^32), with `t0`, `t1` in GF(2^16),
/// `z2^2 = z2 + a2`. Three serve each of `t0`, `a2 t1` and `t0 + t1`. The three of `x = x0 + x1 z1`, with
/// `z1^2 = z1 + a1`, multiply a byte by `x0`, `a1 x1` and `x0 + x1`. A twiddle in GF(2^16) needs the first
/// three, one in F8 the first.
pub type Tw = [u64; 9];
/// The matrices of `Tw` for the element `w`, which must lie in the subfield GF(2^32).
fn matrices(w: K) -> Tw {
    let (z1, z2) = (BASES.cantor[8], BASES.cantor[16]);
    let a1 = phi_inv(z1 * z1 + z1) as u8;
    let by = |x: u8| gfni_matrix(from_fn(|b| f8_mul(x, 1 << b)));
    let three = |x: u64| [by(x as u8), by(f8_mul(a1, (x >> 8) as u8)), by((x ^ x >> 8) as u8)];
    let t = phi_inv(w);
    assert!(t >> 32 == 0);
    let m = [three(t), three(phi_inv(phi(t >> 16) * (z2 * z2 + z2))), three(t ^ t >> 16)];
    from_fn(|i| m[i / 3][i % 3])
}
/// The matrices of the sum of two twiddles.
#[inline(always)]
fn add(a: Tw, b: &Tw) -> Tw {
    from_fn(|i| a[i] ^ b[i])
}
/// Entry `256 i + x` holds the matrices of `omega(x << 8 i)`. The matrices are linear in the argument of
/// `omega`.
static BYTES: LazyLock<Vec<Tw>> = LazyLock::new(|| {
    let mut t = vec![[0; 9]; 1024];
    for i in 0..t.len() {
        let x = i & 255;
        if x.is_power_of_two() {
            t[i] = matrices(BASES.cantor[8 * (i >> 8) + x.ilog2() as usize])
        } else if x != 0 {
            t[i] = add(t[i & (i - 1)], &t[i - x + (1 << x.trailing_zeros())])
        }
    }
    t
});
/// The matrices of `omega(tau)`, for `tau` below 2^32.
#[inline]
pub fn twiddle(tau: usize) -> Tw {
    let t = &BYTES[..1024];
    (1..4).fold(t[tau & 255], |a, i| add(a, &t[256 * i + (tau >> (8 * i) & 255)]))
}
/// The bytes of the least subfield that holds `omega(tau)` and `omega` of all smaller arguments.
pub fn class(tau: usize) -> usize {
    if tau < 1 << 8 {
        1
    } else if tau < 1 << 16 {
        2
    } else {
        4
    }
}
/// The count of matrices that a twiddle of a class uses.
const fn count(class: usize) -> usize {
    [0, 1, 3, 0, 9][class]
}
/// The most layers of a tile.
pub const MAX_LAYERS: usize = 12;
/// The twiddles of a tile: for each layer, its class and the matrices of its blocks one after another.
#[derive(Clone, Copy)]
pub struct Layers {
    /// The count of layers of the tile.
    n: usize,
    /// The class of each layer, lowest first.
    class: [usize; MAX_LAYERS],
    /// Where the matrices of each layer start.
    at: [SyncPtr<u64>; MAX_LAYERS],
}
/// The words of the table of a tile of `n` layers.
pub const fn table_words(n: usize) -> usize {
    9 << n
}
/// Fills `tab` with the twiddles of layers `lo` to `n - 1` of a tile of 2^n rows whose index above the tile
/// is `upper`.
///
/// # Safety
/// `lo <= n <= MAX_LAYERS`, `(upper + 1) << n` is at most 2^32, and `tab` is writable for
/// `table_words(n - lo)` words. The result points into `tab`, which must stay alive and unchanged while the
/// result is used.
pub unsafe fn layers(tab: *mut u64, n: usize, lo: usize, upper: usize) -> Layers {
    let mut o = Layers { n, class: [1; MAX_LAYERS], at: [SyncPtr(tab); MAX_LAYERS] };
    for l in lo..n {
        let (blocks, first) = (1usize << (n - 1 - l), upper << (n - l));
        let class = class(first + 2 * (blocks - 1));
        // SAFETY: a layer keeps to the words from 9 blocks to 18 blocks of tab. As blocks is a power of two of
        // at most 2^(n - 1 - lo), these ranges lie in the table_words(n - lo) words of the contract, and no two
        // layers meet. The nine words written here lie in the range.
        let (k, at) = (count(class), unsafe { tab.add(9 * blocks) });
        unsafe { at.copy_from_nonoverlapping(twiddle(first).as_ptr(), 9) };
        // Block j has tau = first + 2 j, so each bit of j adds one twiddle.
        for bit in 0..n - 1 - l {
            // SAFETY: this step reads the first 2^bit entries of k words, which earlier steps wrote, and writes
            // the next 2^bit. They end at word k 2^(bit + 1) of the range, and that is at most 9 blocks.
            unsafe {
                let (x, to) = (twiddle(2 << bit), at.add(k << bit));
                if k == 9 {
                    for j in 0..1 << bit {
                        *(to.add(9 * j) as *mut Tw) = add(*(at.add(9 * j) as *const Tw), &x)
                    }
                } else {
                    for j in 0..1 << bit {
                        (0..k).for_each(|i| *to.add(k * j + i) = *at.add(k * j + i) ^ x[i])
                    }
                }
            }
        }
        (o.class[l], o.at[l]) = (class, SyncPtr(at))
    }
    o
}
/// Computes `u += t v` on `W` planes, for a twiddle of class `F` whose matrix i is `t(i)` in each lane.
/// `W` is 2 or 4 and at least `F`.
#[inline(always)]
fn mul_add<const F: usize, const W: usize>(u: &mut [V; W], v: &[V; W], t: impl Fn(usize) -> V) {
    let by = |x: V, i: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x, t(i));
    let three = |a: V, b: V, i: usize| [by(a, i), by(b, i + 1), by(xor(a, b), i + 2)];
    if F == 1 {
        for s in 0..W {
            u[s] = xor(u[s], by(v[s], 0))
        }
    } else if F == 2 {
        for s in (0..W).step_by(2) {
            let m = three(v[s], v[s + 1], 0);
            u[s] = xor3(u[s], m[0], m[1]);
            u[s + 1] = xor3(u[s + 1], m[0], m[2])
        }
    } else {
        let m = three(v[0], v[1], 0);
        let (x, y) = (xor3(u[0], m[0], m[1]), xor3(u[1], m[0], m[2]));
        let (z, w) = (xor3(u[W - 2], m[0], m[1]), xor3(u[W - 1], m[0], m[2]));
        let n = three(v[W - 2], v[W - 1], 3);
        (u[0], u[1]) = (xor3(x, n[0], n[1]), xor3(y, n[0], n[2]));
        let p = three(xor(v[0], v[W - 2]), xor(v[1], v[W - 1]), 6);
        (u[W - 2], u[W - 1]) = (xor3(z, p[0], p[1]), xor3(w, p[0], p[2]))
    }
}
/// Where a pass reads or writes rows of planes.
#[derive(Clone, Copy)]
pub struct View {
    /// The first word of row 0.
    pub ptr: *mut u64,
    /// The words between runs of rows.
    pub run: usize,
    /// The base-two log of the count of rows in a run.
    pub log_run: usize,
    /// Rows from this index on are zero and have no memory.
    pub held: usize,
    /// The words between the rows of a run.
    pub row: usize,
    /// The words between the pairs of planes of a row.
    pub pair: usize,
}
impl View {
    /// Rows that lie `row` words apart, with the pairs of each row one after another.
    pub fn rows(ptr: *mut u64, row: usize) -> View {
        View { ptr, run: row, log_run: 0, held: usize::MAX, row, pair: 16 }
    }
    /// The address of the first pair of row `r`.
    #[inline(always)]
    pub fn at(&self, r: usize) -> *mut u64 {
        self.ptr.wrapping_add((r >> self.log_run) * self.run + (r & ((1 << self.log_run) - 1)) * self.row)
    }
    /// The words between two rows whose indices differ in bit `beta` alone.
    #[inline(always)]
    fn apart(&self, beta: usize) -> usize {
        if beta < self.log_run { self.row << beta } else { self.run << (beta - self.log_run) }
    }
}
/// Bit i of `dead` says that the rows with index i mod 8 are zero. Layers from `beta` up mix only rows that
/// agree mod 2^beta, so such rows stay zero if all of them are. The result has bit r mod 8 set for each such
/// r.
pub fn still_dead(dead: u8, beta: usize) -> u8 {
    (beta..3).fold(dead, |d, b| d & d.rotate_left(1 << b))
}
/// Writes zeros to the first `pairs` pairs of the first `rows` rows of `dst`.
///
/// # Safety
/// `dst` is writable by this thread alone at these pairs. With `NT`, their vectors are 64-byte aligned.
#[cold]
#[inline(never)]
unsafe fn zeros<const NT: bool>(dst: View, rows: usize, pairs: usize) {
    for (k, p) in (0..rows).flat_map(|k| (0..2 * pairs).map(move |p| (k, p))) {
        // SAFETY: q is plane p mod 2 of pair p / 2 of row k, which the contract makes writable and aligned.
        unsafe {
            let q = dst.at(k).add(p / 2 * dst.pair + 8 * (p & 1));
            if NT { _mm512_stream_si512(q as *mut _, zero()) } else { store(q, zero()) }
        }
    }
}
/// `R` fused layers on the given blocks of 2^(beta + R) rows, `W` planes at a time. The lowest fused layer
/// pairs rows at distance 2^beta. With `CUT`, the rows of `src` from `held` on count as zero.
///
/// # Safety
/// As for `tile`, for `src` and `dst` and the layers `beta` to `beta + R - 1`. The blocks lie in the tile.
#[inline(always)]
unsafe fn pass<
    const R: usize,
    const W: usize,
    const F2: usize,
    const F1: usize,
    const F0: usize,
    const NT: bool,
    const CUT: bool,
>(
    [src, dst]: [View; 2],
    pairs: usize,
    beta: usize,
    tw: &Layers,
    blocks: Range<usize>,
    dead: u8,
) {
    // SAFETY: the one caller below passes vectors of the pairs of dst, which are aligned if NT.
    let put =
        |q: *mut u64, v: V| unsafe { if NT { _mm512_stream_si512(q as *mut _, v) } else { store(q, v) } };
    let dead = still_dead(dead, beta);
    let (sj, dj, units) = (src.apart(beta), dst.apart(beta), pairs / (W / 2));
    let (k0, k1, k2) = (count(F0) << (R - 1), count(F1) << (R.max(2) - 2), count(F2));
    let first = |l: usize, k: usize| tw.at[beta + l.min(R - 1)].get().wrapping_add(blocks.start * k);
    let (mut t0, mut t1, mut t2) = (first(0, k0), first(1, k1), first(2, k2));
    let (mut from, mut to) = (src.at(blocks.start << (beta + R)), dst.at(blocks.start << (beta + R)));
    // Where the rows follow one another with no gap, one loop takes all units of a block.
    let (ss, ds) = (W / 2 * src.pair, W / 2 * dst.pair);
    let dense = |v: View, step: usize| v.row == units * step && v.run == v.row << v.log_run;
    let (rows, units) =
        if dead == 0 && dense(src, ss) && dense(dst, ds) { (1, units << beta) } else { (1 << beta, units) };
    let (ends, last) = ((1 << src.log_run) - 1, (src.run + src.row).wrapping_sub(src.row << src.log_run));
    // The matrices that fit beside the rows stay in registers.
    let kept = if W << R <= 8 || F0 == 1 { k0 } else { 0 };
    let held = src.held >> beta;
    for _ in blocks {
        // SAFETY: a block covers 2^(R - 1), 2^(R - 2) and one block of the three layers, whose classes are F0,
        // F1 and F2. So their tables hold k0, k1 and k2 words for it, from t0, t1 and t2. Each read has an
        // index below that count: kept is k0 or zero, and the butterflies ask for less than k0.
        let read = |t: *mut u64, i: usize| splat(unsafe { *t.add(i) });
        let h2: [V; 3] = from_fn(|i| if R > 2 && i < k2 { read(t2, i) } else { zero() });
        let h1: [V; 9] = from_fn(|i| if R > 1 && i < k1 { read(t1, i) } else { zero() });
        let h0: [V; 9] = from_fn(|i| if i < kept { read(t0, i) } else { zero() });
        let low = |i: usize| if i < kept { h0[i] } else { read(t0, i) };
        let (mut row, mut into) = (from, to);
        for r in 0..rows {
            let (mut s, mut o) = (row, into);
            row = row.wrapping_add(if (r + 1) & ends == 0 { last } else { src.row });
            into = into.wrapping_add(dst.row);
            if dead >> (r & 7) & 1 == 1 {
                if s != o {
                    // SAFETY: dst has no runs, so its rows r + k 2^beta of this block lie dj words apart.
                    unsafe { zeros::<NT>(View { pair: dst.pair, ..View::rows(o, dj) }, 1 << R, pairs) }
                }
                continue;
            }
            for _ in 0..units {
                let mut a = [[zero(); W]; 8];
                for k in 0..1 << R {
                    let q = [s.wrapping_add(k * sj), s.wrapping_add(k * sj + (W / 4) * src.pair)];
                    if !CUT || k < held {
                        // SAFETY: q names one or two pairs of row r + k 2^beta of the block, since no bit from
                        // beta on lies inside a run unless src has none. With CUT the tile is one block and
                        // held a multiple of 2^beta, so the test leaves out the rows with no memory.
                        a[k] = from_fn(|p| unsafe { load(q[p / 2].add(8 * (p & 1))) })
                    }
                }
                macro_rules! bf {
                    ($f:ident, $t:expr, $($i:literal $j:literal),*) => {{ $(
                        let v = a[$j];
                        mul_add::<$f, W>(&mut a[$i], &v, $t);
                        a[$j] = from_fn(|s| xor(a[$i][s], v[s]));
                    )* }};
                }
                if R > 2 {
                    bf!(F2, |i| h2[i], 0 4, 1 5, 2 6, 3 7);
                    bf!(F1, |i| h1[count(F1) + i], 4 6, 5 7);
                    bf!(F0, |i| low(2 * count(F0) + i), 4 5);
                    bf!(F0, |i| low(3 * count(F0) + i), 6 7);
                }
                if R > 1 {
                    bf!(F1, |i| h1[i], 0 2, 1 3);
                    bf!(F0, |i| low(count(F0) + i), 2 3);
                }
                bf!(F0, low, 0 1);
                for k in 0..1 << R {
                    // The same pairs of the same rows in dst. All were read above, so dst may be src.
                    let q = [o.wrapping_add(k * dj), o.wrapping_add(k * dj + (W / 4) * dst.pair)];
                    for p in 0..W {
                        put(q[p / 2].wrapping_add(8 * (p & 1)), a[k][p])
                    }
                }
                (s, o) = (s.wrapping_add(ss), o.wrapping_add(ds))
            }
        }
        (from, to) = (from.wrapping_add(sj << R), to.wrapping_add(dj << R));
        (t0, t1, t2) = (t0.wrapping_add(k0), t1.wrapping_add(k1), t2.wrapping_add(k2))
    }
}
/// Runs `pass` with `R` equal to `r` and the classes that `tw` gives these layers.
///
/// # Safety
/// As for `pass`.
#[inline(never)]
unsafe fn pass_dyn<const NT: bool, const CUT: bool>(
    r: usize,
    v: [View; 2],
    pairs: usize,
    beta: usize,
    tw: &Layers,
    blocks: Range<usize>,
    dead: u8,
) {
    macro_rules! go {
        ($($r:literal $w:literal $a:literal $b:literal $c:literal),*) => {
            match (r, tw.class[beta + 2 * (r > 2) as usize], tw.class[beta + (r > 1) as usize], tw.class[beta]) {
                // SAFETY: the contract is that of pass, and the classes are those that tw holds.
                $(($r, $a, $b, $c) => unsafe { pass::<$r, $w, $a, $b, $c, NT, CUT>(v, pairs, beta, tw, blocks, dead) },)*
                _ => unreachable!("tile fuses no such layers"),
            }
        };
    }
    // A layer's arguments of omega have one bit more than those of the layer above, so a class is followed by
    // itself or by the next. An entry is R, W and the classes from the top; a layer left out repeats the
    // lowest.
    go!(3 2 1 1 1, 3 2 1 1 2, 3 2 1 2 2, 3 2 2 2 2, 2 2 1 1 1, 2 2 2 1 2, 2 2 2 2 2, 2 4 4 2 4, 2 4 4 4 4,
        1 2 1 1 1, 1 2 2 2 2, 1 4 4 4 4)
}
/// The given layers, from the top down, of a tile of 2^n rows with `pairs` pairs of planes a row.
/// It reads `src`, works in `tmp` and writes `dst`, with streaming stores if `nt`.
/// `dead` names rows of zeros, on which work is skipped.
///
/// # Safety
/// There is at least one layer. All layers lie below `tw.n` and at or above the `lo` that built `tw`.
/// The table of `tw` is alive.
/// `src` is readable, and `tmp` and `dst` are writable by this thread alone, at each pair of each row,
/// but for the rows of `src` from `held` on. `tmp` and `dst` come from `View::rows`, with any pair.
/// If `src` does not, `nt` is false, `src` differs from both, and the layers end at `tw.n`.
/// Then let 2^b be the row distance of the lowest layer of the first pass, which takes two or three layers,
/// or all if fewer: b is at least `log_run`, and `held` is a multiple of 2^b or at least 2^n.
/// No thread writes the table while this runs, and no other thread writes `src`.
/// Two views are the same or disjoint.
/// Row i of `src` holds zeros if bit i mod 8 of `still_dead(dead, layers.end)` is set.
/// A pass may read such rows, and where it works in place it leaves them as they are.
/// If a layer has class 4, `pairs` is even, and pairs 2 i and 2 i + 1 are planes 0 to 3 or 4 to 7 of a row.
/// With `nt`, the vectors of `dst` are 64-byte aligned, and the caller fences.
pub unsafe fn tile(v: [View; 3], nt: bool, pairs: usize, tw: &Layers, layers: Range<usize>, dead: u8) {
    assert!(!nt || v[0].held == usize::MAX, "a streaming pass reads all rows");
    let all = 0..1 << (tw.n - layers.end);
    // SAFETY: the blocks are all those of the tile, and there is one at least.
    unsafe { tile_blocks(v, nt, pairs, tw, layers, all, dead) }
}
/// Runs `tile` on the given blocks of 2^layers.end rows.
///
/// # Safety
/// As for `tile`, on the rows of the blocks. There is at least one block, and all lie in the tile.
unsafe fn tile_blocks(
    [src, tmp, dst]: [View; 3],
    nt: bool,
    pairs: usize,
    tw: &Layers,
    layers: Range<usize>,
    blocks: Range<usize>,
    dead: u8,
) {
    let (top, left) = (layers.end, layers.len());
    // Three layers whose lowest has class 4 would not fit the registers.
    let r = if (left % 3 == 0 || left > 7) && tw.class[top - 3] < 4 { 3 } else { left.min(2) };
    if r == left && nt {
        // SAFETY: this pass takes all layers that are left, and tile has tested that src holds all its rows.
        return unsafe { pass_dyn::<true, false>(r, [src, dst], pairs, top - r, tw, blocks, dead) };
    }
    let pass = if src.held < 1 << top { pass_dyn::<false, true> } else { pass_dyn::<false, false> };
    // SAFETY: the top r layers are among the given ones, and the form with CUT runs if rows of src are missing.
    unsafe { pass(r, [src, if r == left { dst } else { tmp }], pairs, top - r, tw, blocks.clone(), dead) };
    // If a block holds more than 256 pairs of planes, that is `pairs` times its rows, its parts are finished
    // one after another, so that each may fit in the first cache.
    let step = if pairs << top > 256 { 1 } else { blocks.len() << r };
    for b in (blocks.start << r..blocks.end << r).step_by(step).filter(|_| r < left) {
        // SAFETY: the pass above wrote these rows of tmp, zeros on the dead ones among them, or found them
        // there. The smaller blocks part the given ones, and a layer is left.
        unsafe { tile_blocks([tmp, tmp, dst], nt, pairs, tw, layers.start..top - r, b..b + step, dead) }
    }
}
/// One half of each of the layers that `t` lists, lowest first: 2^t.len() runs of `rows` rows of `src` give
/// the first `rows` rows of `dst`. A layer adds its twiddle times the upper half of the rows to the lower
/// half. `dead` names rows of zeros, and the rows that `still_dead` keeps of them are not read.
///
/// # Safety
/// `t` has one to three twiddles of the given class or less, and only one if the class is 4.
/// `src` is readable at `pairs` pairs of `rows << t.len()` rows, and `dst` writable at those of `rows` rows,
/// by this thread alone. The views are the same or disjoint, and both come from `View::rows`, with any pair.
/// No other thread writes `src` while this runs. If the class is 4, the pairs are as `tile` needs them.
/// If `dead` is not zero, `rows` is a power of two 2^l, and row i of `src` holds zeros if bit i mod 8 of
/// `still_dead(dead, l)` is set.
pub unsafe fn fold(src: View, dst: View, rows: usize, pairs: usize, class: usize, t: &[Tw], dead: u8) {
    /// The fold with `R` layers, class `F` and `W` planes at a time.
    ///
    /// # Safety
    /// As for `fold`, with the parameters that `fold` picks.
    #[inline(always)]
    unsafe fn go<const R: usize, const F: usize, const W: usize>(
        v: [View; 2],
        rows: usize,
        pairs: usize,
        t: &[Tw],
        dead: u8,
    ) {
        let ([src, dst], dead) = (v, still_dead(dead, rows.trailing_zeros() as usize));
        let jump = src.row * rows;
        for r in 0..rows {
            let (mut s, mut o) = (src.at(r), dst.at(r));
            for _ in 0..pairs / (W / 2) {
                let mut a = [[zero(); W]; 8];
                if dead >> (r & 7) & 1 == 0 {
                    for k in 0..1 << R {
                        // SAFETY: a pair below pairs of row r + k rows, which is below rows << R.
                        a[k] = from_fn(|p| unsafe { load(s.add(k * jump + p / 2 * src.pair + 8 * (p & 1))) })
                    }
                    for l in (0..R).rev() {
                        for k in 0..1 << l {
                            let v = a[k + (1 << l)];
                            mul_add::<F, W>(&mut a[k], &v, |i| splat(t[l][i]))
                        }
                    }
                }
                for p in 0..W {
                    // SAFETY: the same pairs of row r of dst. No later step reads them if dst is src.
                    unsafe { store(o.add(p / 2 * dst.pair + 8 * (p & 1)), a[0][p]) }
                }
                (s, o) = (s.wrapping_add(W / 2 * src.pair), o.wrapping_add(W / 2 * dst.pair))
            }
        }
    }
    // SAFETY: R is t.len() by the contract, and four planes are taken at once for class 4 alone.
    unsafe {
        match (t.len(), class) {
            (1, 4) => go::<1, 4, 4>([src, dst], rows, pairs, t, dead),
            (1, _) => go::<1, 2, 2>([src, dst], rows, pairs, t, dead),
            (2, _) => go::<2, 2, 2>([src, dst], rows, pairs, t, dead),
            (_, 1) => go::<3, 1, 2>([src, dst], rows, pairs, t, dead),
            _ => go::<3, 2, 2>([src, dst], rows, pairs, t, dead),
        }
    }
}
/// Entry `256 i + x` holds the matrices of the word whose byte i in the tower basis is x, for i below 2.
static TOWER: LazyLock<Vec<Tw>> =
    LazyLock::new(|| (0..512).map(|i| matrices(phi((i & 255) << (8 * (i >> 8))))).collect());
/// A node one layer below the top of a tile.
struct Step {
    /// The bits in which its index differs from that of the node before.
    flip: usize,
    /// The twiddle of the layer below.
    tau: u64,
    /// The targets in its lower half lie from `ends[0]`, and those in its upper half from `ends[1]` to
    /// `ends[2]`.
    ends: [usize; 3],
}
/// All layers of a tile of 2^m rows at once, for a few targets: a target is one row of the encoded tile in
/// one coset. The top four layers have twiddles in F8 and join 16 rows. A target takes the result times a
/// weight in GF(2^16), the product of its twiddles of the lower layers. Nodes follow one another by sums
/// alone.
pub struct Walk {
    /// The F8 matrices of `twiddle(2 << b)`, for b below 4.
    basis: [u64; 4],
    steps: Vec<Step>,
    /// The twiddles of each target in the fourth and the third layer.
    top: Vec<[u64; 2]>,
    /// Entry `h top.len() + i` is the weight of target i for the rows whose index below the top four bits is
    /// h.
    low: Vec<[u64; 3]>,
}
impl Walk {
    /// The words of scratch that `add` needs.
    pub const SCRATCH: usize = 5 * 128;
    /// A target is given by its coset and, in the low `m` bits, its row. Panics unless `m` is at least 4, the
    /// targets are sorted, and each lies below 2^16 and below 2^(m + 4).
    pub fn new(targets: &[usize], m: usize) -> Walk {
        assert!(m >= 4 && targets.is_sorted() && targets.iter().all(|g| g >> 16 == 0 && g >> (m + 4) == 0));
        let (mut steps, mut first) = (vec![], 0);
        for of in targets.chunk_by(|x, y| x >> (m - 1) == y >> (m - 1)) {
            let (node, lower) = (of[0] >> (m - 1), of.partition_point(|g| g >> (m - 2) & 1 == 0));
            steps.push(Step {
                flip: node,
                tau: twiddle(2 * node)[0],
                ends: [first, first + lower, first + of.len()],
            });
            first += of.len()
        }
        // In the order of the Gray code, neighbouring indices differ in one bit.
        steps.sort_by_key(|s| (0..3).fold(s.flip, |x, i| x ^ x >> (1 << i)));
        (1..steps.len()).rev().for_each(|i| steps[i].flip ^= steps[i - 1].flip);
        let path = |g: usize| (0..m - 4).map(|l| omega((g >> l) as u64)).collect();
        let paths: Vec<Vec<K>> = targets.iter().map(|&g| path(g)).collect();
        let mut low = vec![[0; 3]; targets.len() << (m - 4)];
        low.par_chunks_mut(targets.len().max(1)).enumerate().for_each(|(h, row)| {
            for (o, path) in row.iter_mut().zip(&paths) {
                let used = path.iter().enumerate().filter(|(l, _)| h >> l & 1 == 1);
                let t = phi_inv(used.fold(K::ONE, |w, (_, t)| w * *t)) as usize;
                *o = from_fn(|i| TOWER[t & 255][i] ^ TOWER[256 + (t >> 8)][i])
            }
        });
        let top = targets.iter().map(|g| from_fn(|i| twiddle(g >> (m - 4 + i))[0])).collect();
        Walk { basis: from_fn(|i| twiddle(2 << i)[0]), steps, top, low }
    }
    /// Adds to the pair of planes of each target its share of the 16 rows whose index below the top four bits
    /// is `h`. `src` holds these rows, and row i of `dst` the pair of target i. It prefetches the rows that
    /// lie from `next` on.
    ///
    /// # Safety
    /// `src` and `dst` come from `View::rows`. `src` is readable at the first pair of 16 rows, `dst` is
    /// readable and writable at the first pair of a row for each target, and `tab` is writable for `SCRATCH`
    /// words. The three are disjoint, no other thread writes `src` while this runs, and none touches `dst` or
    /// `tab`. Since `new` builds the steps, each flip is below 32 and each end at most the count of targets.
    #[inline(never)]
    pub unsafe fn add(&self, src: View, dst: View, h: usize, tab: *mut u64, next: *const u64) {
        let low = &self.low[h * self.top.len()..][..self.top.len()];
        let by = |x: V, m: V| _mm512_gf2p8affine_epi64_epi8::<0>(x, m);
        // Part b + 1 of tab holds the upper eight rows times matrix b of the basis, and part 0 the rows
        // alone.
        let basis: [V; 4] = from_fn(|b| splat(self.basis[b]));
        for i in 0..16 {
            // SAFETY: the first pair of rows 8 to 15 of src, and five parts of 128 words in tab.
            unsafe {
                let v = load(src.ptr.add((8 + i / 2) * src.row + 8 * (i & 1)));
                store(tab.add(8 * i), v);
                (0..4).for_each(|b| store(tab.add(128 * (b + 1) + 8 * i), by(v, basis[b])))
            }
        }
        // SAFETY: the first pair of rows 0 to 7 of src.
        let mut u: [[V; 2]; 8] = from_fn(|i| from_fn(|p| unsafe { load(src.ptr.add(i * src.row + 8 * p)) }));
        for (k, s) in self.steps.iter().enumerate() {
            _mm_prefetch::<_MM_HINT_T1>(next.wrapping_add((k >> 1) * src.row + 8 * (k & 1)) as *const i8);
            let mut flip = s.flip;
            while flip != 0 {
                let t = tab.wrapping_add(128 * flip.trailing_zeros() as usize);
                // SAFETY: a flip is below 32, so t starts one of the five parts written above.
                u = from_fn(|i| from_fn(|p| xor(u[i][p], unsafe { load(t.add(16 * i + 8 * p)) })));
                flip &= flip - 1
            }
            let tau = splat(s.tau);
            let mut a: [[V; 2]; 4] = from_fn(|i| from_fn(|p| xor(u[i][p], by(u[4 + i][p], tau))));
            for half in 0..2 {
                for q in s.ends[half]..s.ends[half + 1] {
                    // SAFETY: q is below the count of targets, which is the length of top and of low, and
                    // dst holds a pair for each target. The loads and stores below keep to that pair.
                    let (c, d, to) = unsafe {
                        (self.top.get_unchecked(q), low.get_unchecked(q), dst.ptr.add(q * dst.row))
                    };
                    let (c0, c1) = (splat(c[0]), splat(c[1]));
                    let x =
                        from_fn(|p| xor3(a[0][p], by(a[2][p], c1), by(xor(a[1][p], by(a[3][p], c1)), c0)));
                    let mut sum = from_fn(|p| unsafe { load(to.add(8 * p)) });
                    mul_add::<2, 2>(&mut sum, &x, |i| splat(d[i]));
                    (0..2).for_each(|p| unsafe { store(to.add(8 * p), sum[p]) })
                }
                a = from_fn(|i| from_fn(|p| xor(a[i][p], u[4 + i][p])))
            }
        }
    }
}
/// An F2-linear map on words, given as matrices, on the planes of 64 words. Entry `8 q + s` maps byte s to
/// byte q.
#[inline(always)]
pub fn map_planes(m: &[u64; 64], p: [V; 8]) -> [V; 8] {
    from_fn(|q| {
        let f = |s: usize| affine(p[s], m[8 * q + s]);
        xor(xor3(xor3(f(0), f(1), f(2)), f(3), f(4)), xor3(f(5), f(6), f(7)))
    })
}
/// The column whose bytes lie at place `j` of a plane. `unpack` then gives column `8 v + w` in lane w of
/// vector v.
pub const fn column(j: usize) -> usize {
    (j & 14) << 2 | (j >> 4) << 1 | j & 1
}
/// The words of a row from its planes: lane w of vector v is the word of column `8 v + w`.
#[inline(always)]
pub fn unpack(p: [V; 8]) -> [V; 8] {
    let a: [V; 8] = from_fn(|i| {
        let (x, y) = (p[2 * (i & 3)], p[2 * (i & 3) + 1]);
        if i < 4 { _mm512_unpacklo_epi8(x, y) } else { _mm512_unpackhi_epi8(x, y) }
    });
    let b: [V; 8] = from_fn(|i| {
        let (x, y) = (a[(i & 4) + 2 * (i & 1)], a[(i & 4) + 2 * (i & 1) + 1]);
        if i & 2 == 0 { _mm512_unpacklo_epi16(x, y) } else { _mm512_unpackhi_epi16(x, y) }
    });
    from_fn(|i| {
        let (x, y) = (b[i & 6], b[(i & 6) + 1]);
        if i & 1 == 0 { _mm512_unpacklo_epi32(x, y) } else { _mm512_unpackhi_epi32(x, y) }
    })
}
#[cfg(test)]
mod tests;
