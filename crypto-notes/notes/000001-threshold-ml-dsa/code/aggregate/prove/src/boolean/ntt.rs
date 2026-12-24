//! The code `Enc` of specs/aggregate-proof-system.md, section 4, as an additive NTT on the Cantor basis.
//! Layer b, from the top layer down to 0, maps rows u and v at distance 2^b to u + t v and u + t v + v.
//! Here t is `cm` at twice the index of the block of 2^(b+1) rows that holds them.
//! The vector passes work on words in the tower basis, and each twiddle acts through a byte pattern.
use crate::boolean::field::*;
use crate::boolean::simd::*;
use std::sync::LazyLock;

/// Multiplication by one element of the 32-bit subfield, as four dwords of byte factors.
/// Byte k of each dword of a product is the sum over m of byte k of pattern dword m times input byte k XOR m.
pub type Pat = [u32; 4];
/// The pattern of each Cantor basis element `cb_i`, for i below 32.
static BASIS: LazyLock<[Pat; 32]> = LazyLock::new(|| {
    crate::boolean::arr::from_fn(|i| {
        let w = BASES.cantor[i];
        let col: [u64; 4] = crate::boolean::arr::from_fn(|j| {
            let c = phi_inv(w * BASES.tower[8 * j]);
            assert!(c >> 32 == 0);
            c
        });
        crate::boolean::arr::from_fn(|m| {
            (0..4).fold(0u32, |a, k| a | ((((col[k ^ m] >> (8 * k)) & 255) as u32) << (8 * k)))
        })
    })
});
/// Adds two patterns, which adds the elements that they multiply by.
#[inline(always)]
pub fn pxor(a: Pat, b: Pat) -> Pat {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}
/// The pattern of `cm(tau)`, the sum of `cb_i` over the set bits i of `tau`, which must fit in 32 bits.
pub fn pattern(mut tau: u64) -> Pat {
    assert!(tau >> 32 == 0);
    let b = &*BASIS;
    let mut p = [0; 4];
    while tau != 0 {
        p = pxor(p, b[tau.trailing_zeros() as usize]);
        tau &= tau - 1;
    }
    p
}
/// Log2 of the length of `LOW`.
pub const LOW_LOG: usize = 14;
/// Entry j is the pattern of `cm(2 j)`.
pub static LOW: LazyLock<Vec<Pat>> = LazyLock::new(|| {
    let mut t = vec![[0u32; 4]; 1 << LOW_LOG];
    for j in 1..t.len() {
        t[j] = pxor(t[j & (j - 1)], BASIS[j.trailing_zeros() as usize + 1]);
    }
    t
});
/// The class of the twiddles of layer `b` in a code of length 2^log_len.
/// The class is the byte width, 1, 2 or 4, of the subfield that holds these twiddles.
pub fn class(log_len: usize, b: usize) -> usize {
    let d = log_len - b;
    if d <= 8 {
        1
    } else if d <= 16 {
        2
    } else {
        4
    }
}

/// Builds the row of `SH` for `m`.
const fn shuf(m: usize) -> [u8; 64] {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = ((i & 15) ^ m) as u8;
        i += 1;
    }
    t
}
/// Shuffle indices for `sw`: row m - 1 takes byte i XOR m of each 16-byte lane to byte i.
static SH: [[u8; 64]; 3] = [shuf(1), shuf(2), shuf(3)];
/// Moves byte i XOR m of each 16-byte lane of `v` to byte i, for `m` from 1 to 3.
#[inline(always)]
fn sw(v: V, m: usize) -> V {
    // SAFETY: the load reads the 64 bytes of one row of `SH`.
    unsafe { _mm512_shuffle_epi8(v, _mm512_loadu_si512(SH[m - 1].as_ptr() as *const _)) }
}
/// One butterfly on two vectors: `u` becomes u + t v, then `v` becomes the new u + v.
/// The twiddle t is given by the broadcast pattern `p`, of class `F`.
#[inline(always)]
pub fn bfly<const F: usize>(u: &mut V, v: &mut V, p: &[V; 4]) {
    let x = *v;
    *u = if F == 1 {
        xor(*u, f8mul(x, p[0]))
    } else if F == 2 {
        xor3(*u, f8mul(x, p[0]), f8mul(sw(x, 1), p[1]))
    } else {
        xor3(xor3(*u, f8mul(x, p[0]), f8mul(sw(x, 1), p[1])), f8mul(sw(x, 2), p[2]), f8mul(sw(x, 3), p[3]))
    };
    *v = xor(*u, x);
}
/// Broadcasts each dword of the pattern at `p` to all lanes of one vector.
///
/// # Safety
///
/// `p` must be valid for reads of one `Pat` and aligned for it.
#[inline(always)]
unsafe fn bc(p: *const Pat) -> [V; 4] {
    // SAFETY: the contract of `bc` covers this block, which reads the four dwords of the `Pat` at `p`.
    unsafe {
        let q = p as *const i32;
        [
            _mm512_set1_epi32(*q),
            _mm512_set1_epi32(*q.add(1)),
            _mm512_set1_epi32(*q.add(2)),
            _mm512_set1_epi32(*q.add(3)),
        ]
    }
}

/// Where a pass reads or writes: vector x of row r starts at word `ptr` + r `stride` + 8 x.
#[derive(Clone, Copy)]
pub struct View {
    /// The first word of row 0.
    pub ptr: *mut u64,
    /// The count of words from one row to the next.
    pub stride: usize,
}
/// Applies `R` fused layers to a tile of 2^lr rows of `nv` vectors.
/// The lowest of these layers pairs rows at distance 2^beta, and `tw` gives the patterns of each tile layer.
///
/// # Safety
///
/// The duty of `tile` holds for `src` and `dst`, and beta + `R` is at most `lr`.
#[inline(always)]
unsafe fn pass<const R: usize, const F2: usize, const F1: usize, const F0: usize, const NT: bool>(
    src: View,
    dst: View,
    lr: usize,
    nv: usize,
    beta: usize,
    tw: &[*const Pat],
) {
    // SAFETY: the contract of `pass` covers this block. Block blk touches rows below (blk + 1) 2^(beta + R),
    // at most 2^lr, and reads at most 2^(lr - 1 - l) patterns from `tw[l]`.
    unsafe {
        let d = 1usize << beta;
        for blk in 0..1usize << (lr - beta - R) {
            let r0 = blk << (beta + R);
            let (t0, t1, t2) = (
                tw[beta].add(blk << (R - 1)),
                if R > 1 { tw[beta + 1].add(blk << (R.max(2) - 2)) } else { tw[beta] },
                if R > 2 { tw[beta + 2].add(blk) } else { tw[beta] },
            );
            for r in r0..r0 + d {
                for x in 0..nv {
                    let s = src.ptr.add(r * src.stride + 8 * x);
                    let o = dst.ptr.add(r * dst.stride + 8 * x);
                    let mut a = [zero(); 8];
                    for k in 0..1 << R {
                        a[k] = load(s.add(k * d * src.stride));
                    }
                    macro_rules! bf {
                        ($f:ident, $i:expr, $j:expr, $p:expr) => {{
                            let (mut u, mut v) = (a[$i], a[$j]);
                            bfly::<$f>(&mut u, &mut v, $p);
                            a[$i] = u;
                            a[$j] = v;
                        }};
                    }
                    if R > 2 {
                        let p = bc(t2);
                        bf!(F2, 0, 4, &p);
                        bf!(F2, 1, 5, &p);
                        bf!(F2, 2, 6, &p);
                        bf!(F2, 3, 7, &p);
                    }
                    if R > 1 {
                        let p = bc(t1);
                        bf!(F1, 0, 2, &p);
                        bf!(F1, 1, 3, &p);
                        if R > 2 {
                            let p = bc(t1.add(1));
                            bf!(F1, 4, 6, &p);
                            bf!(F1, 5, 7, &p);
                        }
                    }
                    bf!(F0, 0, 1, &bc(t0));
                    if R > 1 {
                        bf!(F0, 2, 3, &bc(t0.add(1)));
                    }
                    if R > 2 {
                        bf!(F0, 4, 5, &bc(t0.add(2)));
                        bf!(F0, 6, 7, &bc(t0.add(3)));
                    }
                    for k in 0..1 << R {
                        let q = o.add(k * d * dst.stride);
                        if NT { _mm512_stream_si512(q as *mut _, a[k]) } else { store(q, a[k]) }
                    }
                }
            }
        }
    }
}
/// Runs `pass` with the const parameters that `r` and the classes in `cls` of layers beta and up select.
///
/// # Safety
///
/// `r` is 1, 2 or 3, and the duty of `pass` holds for `R` equal to `r`.
#[inline(never)]
unsafe fn pass_dyn<const NT: bool>(
    r: usize,
    cls: &[usize],
    src: View,
    dst: View,
    lr: usize,
    nv: usize,
    beta: usize,
    tw: &[*const Pat],
) {
    // SAFETY: the contract of `pass_dyn` is that of `pass`, and each arm calls it with `R` equal to `r`.
    unsafe {
        macro_rules! go {
            ($r:literal, $a:literal, $b:literal, $c:literal) => {
                pass::<$r, $a, $b, $c, NT>(src, dst, lr, nv, beta, tw)
            };
        }
        let c = |k: usize| if k < r { cls[beta + k] } else { 0 };
        match (r, c(2), c(1), c(0)) {
            (3, 1, 1, 1) => go!(3, 1, 1, 1),
            (3, 1, 1, 2) => go!(3, 1, 1, 2),
            (3, 1, 2, 2) => go!(3, 1, 2, 2),
            (3, 2, 2, 2) => go!(3, 2, 2, 2),
            (3, 2, 2, 4) => go!(3, 2, 2, 4),
            (3, 2, 4, 4) => go!(3, 2, 4, 4),
            (3, ..) => go!(3, 4, 4, 4),
            (2, _, 1, 1) => go!(2, 1, 1, 1),
            (2, _, 1, 2) => go!(2, 1, 1, 2),
            (2, _, 2, 2) => go!(2, 1, 2, 2),
            (2, _, 2, 4) => go!(2, 1, 2, 4),
            (2, ..) => go!(2, 1, 4, 4),
            (_, _, _, 1) => go!(1, 1, 1, 1),
            (_, _, _, 2) => go!(1, 1, 1, 2),
            _ => go!(1, 1, 1, 4),
        }
    }
}
/// Runs all `lr` layers of one tile: it reads `src`, works in `tmp` and writes `dst`.
/// It uses streaming stores on `dst` if `nt`. Entry l of `cls` is the class of tile layer l.
///
/// # Safety
///
/// `src` must be readable, and `tmp` and `dst` writable by this thread alone, at 8 `nv` words of each row.
/// Rows are the 2^lr rows of each view, and `tmp` is touched only if `lr` is above 3. Two views are either
/// the same or disjoint. Each `tw[l]`, for l below `lr`, points at 2^(lr - 1 - l) patterns, as `twiddles`
/// gives them. With `nt`, `dst.ptr` is a multiple of 64 bytes, `dst.stride` is a multiple of 8, and the
/// caller fences the stores.
pub unsafe fn tile(
    src: View,
    tmp: View,
    dst: View,
    nt: bool,
    lr: usize,
    nv: usize,
    tw: &[*const Pat],
    cls: &[usize],
) {
    // SAFETY: the contract of `tile` covers each pass. Each pass runs on rows below 2^lr, with beta + r = top
    // <= lr.
    unsafe {
        if lr == 0 {
            for x in 0..nv {
                store(dst.ptr.add(8 * x), load(src.ptr.add(8 * x)));
            }
            return;
        }
        let mut top = lr;
        let mut from = src;
        while top > 0 {
            // Three layers a pass; a remainder of four goes as two and two rather than three and one.
            let r = if top == 4 { 2 } else { top.min(3) };
            let beta = top - r;
            if beta == 0 {
                if nt {
                    pass_dyn::<true>(r, cls, from, dst, lr, nv, 0, tw)
                } else {
                    pass_dyn::<false>(r, cls, from, dst, lr, nv, 0, tw)
                }
            } else {
                pass_dyn::<false>(r, cls, from, tmp, lr, nv, beta, tw)
            }
            // Every pass after the first reads `tmp`, and all but the last also write there.
            from = tmp;
            top = beta;
        }
    }
}
/// Fills `tab` with the twiddle patterns of the hi - lo layers of the tile with index `upper`.
/// It returns one pointer for each tile layer, lowest first, valid while `tab` is not changed or moved.
pub fn twiddles(tab: &mut Vec<Pat>, lo: usize, hi: usize, upper: usize) -> Vec<*const Pat> {
    let n = hi - lo;
    assert!(n <= LOW_LOG + 1);
    tab.resize(1 << n, [0; 4]);
    let low = &*LOW;
    for l in 0..n {
        let cnt = 1usize << (n - 1 - l);
        let base = pattern((upper as u64) << (n - l));
        for j in 0..cnt {
            tab[cnt + j] = pxor(base, low[j]);
        }
    }
    // SAFETY: 1 << (n - 1 - l) is below 2^n, the length of `tab`, so the pointer stays in the allocation.
    (0..n).map(|l| unsafe { tab.as_ptr().add(1 << (n - 1 - l)) }).collect()
}
/// The lane parts of the twiddles of `last3`, each dword twice in a word.
/// Entry 0 is for layer 2, entries 1 and 2 are for layer 1, and entries 3 to 6 are for layer 0.
static LANE: LazyLock<Vec<[[u64; 8]; 4]>> = LazyLock::new(|| {
    (0..7usize)
        .map(|e| {
            let (sh, s) = match e {
                0 => (0, 0),
                1 | 2 => (1, e - 1),
                _ => (2, e - 3),
            };
            crate::boolean::arr::from_fn(|m| {
                crate::boolean::arr::from_fn(|g| {
                    let p = pattern((((g << sh) + s) << 1) as u64)[m] as u64;
                    p | (p << 32)
                })
            })
        })
        .collect()
});
/// The twiddle patterns of layers 2, 1 and 0 for the block of 64 rows with index `blk`, in the lanes of
/// `last3`.
#[inline(always)]
pub fn last3_patterns(blk: usize) -> [[V; 4]; 7] {
    // SAFETY: each load reads the eight words of one row of `LANE`.
    unsafe {
        let base = [pattern((blk as u64) << 4), pattern((blk as u64) << 5), pattern((blk as u64) << 6)];
        let lane = &*LANE;
        crate::boolean::arr::from_fn(|e| {
            let b = &base[match e {
                0 => 0,
                1 | 2 => 1,
                _ => 2,
            }];
            crate::boolean::arr::from_fn(|m| xor(_mm512_set1_epi32(b[m] as i32), load(lane[e][m].as_ptr())))
        })
    }
}
/// Runs layers 2, 1 and 0 on 64 consecutive one-word rows; output vector l, lane g, is row 8 g + l.
///
/// # Safety
///
/// 64 words from `src` must be readable.
#[inline(always)]
pub unsafe fn last3<const F2: usize, const F1: usize, const F0: usize>(
    src: *const u64,
    p: &[[V; 4]; 7],
) -> [V; 8] {
    // SAFETY: the contract of `last3` covers this block, and the loads read words 0 to 63 from `src`.
    unsafe {
        let mut a = transpose8x8_q(crate::boolean::arr::from_fn(|g| load(src.add(8 * g))));
        macro_rules! bf {
            ($f:ident, $i:expr, $j:expr, $p:expr) => {{
                let (mut u, mut v) = (a[$i], a[$j]);
                bfly::<$f>(&mut u, &mut v, &p[$p]);
                a[$i] = u;
                a[$j] = v;
            }};
        }
        bf!(F2, 0, 4, 0);
        bf!(F2, 1, 5, 0);
        bf!(F2, 2, 6, 0);
        bf!(F2, 3, 7, 0);
        bf!(F1, 0, 2, 1);
        bf!(F1, 1, 3, 1);
        bf!(F1, 4, 6, 2);
        bf!(F1, 5, 7, 2);
        bf!(F0, 0, 1, 3);
        bf!(F0, 2, 3, 4);
        bf!(F0, 4, 5, 5);
        bf!(F0, 6, 7, 6);
        a
    }
}
/// Scalar reference for tests: the codeword of `msg`, of power-of-two length, at rate 2^-log_inv_rate.
/// It works on words of `K` in the polynomial basis.
#[cfg(test)]
pub fn encode_slow(msg: &[u64], log_inv_rate: usize) -> Vec<u64> {
    let l = msg.len().trailing_zeros() as usize;
    let mut x: Vec<K> = (0..1usize << log_inv_rate).flat_map(|_| msg.iter().map(|w| K(*w))).collect();
    for b in (0..l).rev() {
        for (j, blk) in x.chunks_mut(2 << b).enumerate() {
            let t = omega((j as u64) << 1);
            let (u, v) = blk.split_at_mut(1 << b);
            for (u, v) in u.iter_mut().zip(v) {
                *u += t * *v;
                *v += *u;
            }
        }
    }
    x.into_iter().map(|k| k.0).collect()
}
