//! The encoding and its leaves on AArch64. The top layers of a long transform go through memory once, in strips that fit a
//! phone's second cache. Runs of 256 points of eight words are then finished and hashed in its first.
use crate::field::omega;
use crate::hash::*;
use crate::neon::*;
use crate::par;
use crate::pcs::{Hankel, Leaves};
use crate::simd::*;

/// The place of point p, with a gap after each 2^gap points. The gaps keep the streams of a pass in different cache sets.
const fn place(p: usize, gap: usize) -> usize {
    p + (p >> gap)
}
#[cfg(not(feature = "no-clmul"))]
std::arch::global_asm!(include_str!("../../../neon/additive_fft.s"), options(raw));
type Pass = unsafe extern "C" fn(*mut u8, usize, usize, usize, *const u8, usize, *const u8, isize, usize, *const u8);
extern "C" {
    fn fft_pass1(
        d: *mut u8,
        a: usize,
        n: usize,
        c: usize,
        e: *const u8,
        g: usize,
        b: *const u8,
        s: isize,
        k: usize,
        x: *const u8,
    );
    fn fft_pass2(
        d: *mut u8,
        a: usize,
        n: usize,
        c: usize,
        e: *const u8,
        g: usize,
        b: *const u8,
        s: isize,
        k: usize,
        x: *const u8,
    );
    fn fft_pass3(
        d: *mut u8,
        a: usize,
        n: usize,
        c: usize,
        e: *const u8,
        g: usize,
        b: *const u8,
        s: isize,
        k: usize,
        x: *const u8,
    );
    fn fft_bottom(p: *const u8, lo: *mut u8, hi: *mut u8, unused: usize, e: *const u8, g: usize, b: *const u8);
}
/// The factors of a transform: that of group g in layer l is base[l] + even[g].
struct Twiddles<'a> {
    base: [X; 20],
    even: &'a [X],
    gap: usize,
}
impl Twiddles<'_> {
    fn new(even: &[X], x0: u64, m: usize, gap: usize) -> Twiddles<'_> {
        Twiddles {
            base: std::array::from_fn(|l| if l < m { Factor::pack(omega(x0 >> (m - 1 - l))) } else { X::zero() }),
            even,
            gap,
        }
    }
    #[inline(always)]
    fn at<const N: usize>(&self, l: usize, g: usize) -> [Factor; N] {
        std::array::from_fn(|i| {
            let k = (i + 1).ilog2() as usize;
            Factor::unpack(self.base[l + k].xor(self.even[(g << k) + i + 1 - (1 << k)]))
        })
    }
}
#[inline(always)]
fn eight(t: &[Factor; 7], [a0, a1, a2, a3, a4, a5, a6, a7]: &mut [X; 8]) {
    t[0].butterfly(a0, a4);
    t[0].butterfly(a1, a5);
    t[0].butterfly(a2, a6);
    t[0].butterfly(a3, a7);
    t[1].butterfly(a0, a2);
    t[1].butterfly(a1, a3);
    t[2].butterfly(a4, a6);
    t[2].butterfly(a5, a7);
    t[3].butterfly(a0, a1);
    t[4].butterfly(a2, a3);
    t[5].butterfly(a4, a5);
    t[6].butterfly(a6, a7);
}
/// k <= 3 layers, from layer l on in group g, on 2^k streams of n vectors that begin at place(p + i 2^s).
/// With ahead, the same streams from there on are fetched meanwhile, and dst, on a line boundary, is claimed without being read.
/// # Safety
/// All streams must lie in both arrays, which are the same or do not overlap.
#[inline(never)]
unsafe fn pass(
    tw: &Twiddles,
    k: usize,
    l: usize,
    g: usize,
    src: *const V,
    dst: *mut V,
    p: usize,
    s: usize,
    n: usize,
    ahead: Option<*const V>,
) {
    if ahead.is_none() && !cfg!(feature = "no-clmul") {
        let (f, even, base) =
            ([fft_pass1 as Pass, fft_pass2, fft_pass3][k - 1], tw.even.as_ptr() as _, tw.base[l..].as_ptr() as _);
        let (at, shift) = (dst.add(place(p, tw.gap)) as *mut u8, src as isize - dst as isize);
        return f(at, 64 * place(1 << s, tw.gap), 64 * n, 1, even, g, base, shift, 0, at.wrapping_offset(shift));
    }
    let at: [usize; 8] = std::array::from_fn(|i| 4 * place(p + (i << s), tw.gap));
    let (src, dst) = (src as *const X, dst as *mut X);
    if let (3, Some(ahead)) = (k, ahead) {
        let t = tw.at::<7>(l, g);
        at.iter().for_each(|a| (0..4).for_each(|i| claim(dst.add(a + 4 * i))));
        for i in 0..4 * n {
            let mut a: [X; 8] = std::array::from_fn(|j| *src.add(at[j] + i));
            for j in [at[i % 4 * 2] + i / 4 * 4, at[i % 4 * 2 + 1] + i / 4 * 4] {
                prefetch((ahead as *const X).wrapping_add(j));
                if i + 16 < 4 * n {
                    claim(dst.add(j + 16));
                }
            }
            eight(&t, &mut a);
            (0..8).for_each(|j| *dst.add(at[j] + i) = a[j]);
        }
    } else if k == 3 {
        let t = tw.at::<7>(l, g);
        for i in 0..4 * n {
            let mut a: [X; 8] = std::array::from_fn(|j| *src.add(at[j] + i));
            eight(&t, &mut a);
            (0..8).for_each(|j| *dst.add(at[j] + i) = a[j]);
        }
    } else if k == 2 {
        let t = tw.at::<3>(l, g);
        for i in (0..4 * n).step_by(2) {
            let [mut a0, mut b0, mut a1, mut b1, mut a2, mut b2, mut a3, mut b3]: [X; 8] =
                std::array::from_fn(|j| *src.add(at[j / 2] + i + j % 2));
            t[0].butterfly(&mut a0, &mut a2);
            t[0].butterfly(&mut b0, &mut b2);
            t[0].butterfly(&mut a1, &mut a3);
            t[0].butterfly(&mut b1, &mut b3);
            t[1].butterfly(&mut a0, &mut a1);
            t[1].butterfly(&mut b0, &mut b1);
            t[2].butterfly(&mut a2, &mut a3);
            t[2].butterfly(&mut b2, &mut b3);
            [a0, b0, a1, b1, a2, b2, a3, b3].iter().enumerate().for_each(|(j, a)| *dst.add(at[j / 2] + i + j % 2) = *a);
        }
    } else {
        let t = tw.at::<1>(l, g)[0];
        for i in (0..4 * n).step_by(4) {
            let (mut a, mut b) = (*(src.add(at[0] + i) as *const [X; 4]), *(src.add(at[1] + i) as *const [X; 4]));
            (0..4).for_each(|j| t.butterfly(&mut a[j], &mut b[j]));
            (*(dst.add(at[0] + i) as *mut [X; 4]), *(dst.add(at[1] + i) as *mut [X; 4])) = (a, b);
        }
    }
}
/// The last three layers on 16 points, groups g and g + 1 of layer l. Half i of point j goes to lane j of m[i].
#[inline(never)]
fn bottom(tw: &Twiddles, l: usize, g: usize, b: &[V; 16], m: &mut [V; 16]) {
    if !cfg!(feature = "no-clmul") {
        let (lo, even, base) = (m.as_mut_ptr(), tw.even.as_ptr() as _, tw.base[l..].as_ptr() as _);
        return unsafe { fft_bottom(b.as_ptr() as _, lo as _, lo.add(8) as _, 0, even, g, base) };
    }
    for h in 0..2 {
        let t = tw.at::<7>(l, g + h);
        for q in 0..4 {
            let mut a: [X; 8] = std::array::from_fn(|j| b[8 * h + j].0[q]);
            eight(&t, &mut a);
            let (x, y) = (transpose4([a[0], a[1], a[2], a[3]]), transpose4([a[4], a[5], a[6], a[7]]));
            (0..4).for_each(|k| (m[4 * q + k].0[2 * h], m[4 * q + k].0[2 * h + 1]) = (x[k], y[k]));
        }
    }
}
/// Layers l to end - 1 of u on the points from p on, group by group. The first pass reads src.
unsafe fn passes(tw: &Twiddles, u: usize, mut l: usize, end: usize, mut src: *const V, dst: *mut V, p: usize, points: usize) {
    while l < end {
        let k = if end - l == 4 { 2 } else { (end - l).min(3) };
        for p in (p..p + points).step_by(1 << (u - l)) {
            pass(tw, k, l, p >> (u - l), src, dst, p, u - l - k, 1 << (u - l - k), None);
        }
        (l, src) = (l + k, dst);
    }
}
/// Does DC ZVA work on lines of 64 bytes?
fn claims_lines() -> bool {
    let id: u64;
    unsafe { std::arch::asm!("mrs {}, dczid_el0", out(reg) id, options(nomem, nostack, pure)) };
    id & 31 == 4
}
#[inline(always)]
unsafe fn claim(p: *mut X) {
    std::arch::asm!("dc zva, {}", in(reg) p, options(nostack, preserves_flags))
}
struct Shared(*mut V);
unsafe impl Sync for Shared {}

/// The width of a strip, in points.
const STRIP: usize = 16;

/// The digests of the first n columns of the encoding of msg, which has 2^m positions at most.
pub fn leaves(msg: &[V], f: &Leaves, m: usize, n: usize) -> Vec<Dg> {
    let (ws, total, m) = (f.w.div_ceil(8), f.w + f.ns, m.max(7));
    let (u, gap) = if m > 10 { (8, 8) } else { (m, if m > 8 { m - 3 } else { 8 }) };
    let place = |p: usize| place(p, gap);
    assert!(n % 16 == 0 && (f.ns == 0 || f.ns == 8) && m <= 20);
    let (len, z) = (place(1 << m) + 1, V::zero());
    let mut rows = vec![z; ws * len];
    par::pieces(&mut rows, len, |i, r| msg.chunks(ws).enumerate().for_each(|(p, c)| r[place(p)] = c[i]));
    let even: Vec<X> = (0..1 << (u.max(m - u) - 1)).map(|g| Factor::pack(omega(2 * g))).collect();
    let (key, hankel) = (sides(&f.trees.node(f.level, 0, None)), Hankel::new(&f.a, ws));
    let index = |b: &mut [V; 16], x: u64| {
        b[total % 8 * 2..].fill(z);
        if f.trees.index() == 1 {
            (b[total % 8 * 2], b[total % 8 * 2 + 1]) = count16((f.level as u64) << 40 | x);
        }
    };
    let (mut top, zva) = (vec![z; if m > u { ws * len + 1 } else { 1 }], claims_lines());
    let (mut out, top): (Vec<Dg>, _) = (vec![[0; 4]; n], Shared((top.as_mut_ptr() as usize).next_multiple_of(64) as *mut V));
    for (i, out) in out.chunks_mut(if m > u { 1 << m } else { n }).enumerate() {
        let x0 = (i as u64) << m;
        if m > u {
            let tw = Twiddles::new(&even, x0, m, gap);
            // a task has four strips of one row
            par::each_with(
                ws * 64 / STRIP,
                || (),
                |_, j| unsafe {
                    let (c, top) = (j / (64 / STRIP), &top);
                    let dst = top.0.add(c * len);
                    for o in (j % (64 / STRIP) * 4 * STRIP..).step_by(STRIP).take(4) {
                        let (mut l, mut src) = (0, rows[c * len..][..len].as_ptr());
                        while l < m - u {
                            let k = if m - u - l == 4 { 2 } else { (m - u - l).min(3) };
                            let (s, low) = (m - l - k, 1 << (m - l - k - u));
                            for i in 0..low << l {
                                let next = if i + 1 == low { STRIP as isize - (i * 257) as isize } else { 257 };
                                pass(
                                    &tw,
                                    k,
                                    l,
                                    i / low,
                                    src,
                                    dst,
                                    (i / low << (m - l)) + (i % low << u) + o,
                                    s,
                                    STRIP,
                                    (l == 0 && zva).then(|| src.wrapping_offset(next)),
                                );
                            }
                            (l, src) = (l + k, dst);
                        }
                    }
                },
            );
        }
        let scratch = || (vec![key; 1 << (u - 4)], vec![[[z; 8]; 2]; f.ns << (u - 7)], vec![z; place(1 << u) + 1]);
        par::pieces_with(out, 1 << u, scratch, |(cv, salts, own), k, out| {
            let (x0, groups, top, mut b) = (x0 + (k << u) as u64, out.len() / 16, &top, [z; 16]);
            let tw = Twiddles::new(&even, x0, u, gap);
            let source = |c: usize| {
                if m > u {
                    top.0.wrapping_add(c * len + place(k << u)) as *const V
                } else {
                    rows.as_ptr().wrapping_add(c * len)
                }
            };
            cv.fill(key);
            for (g, s) in salts.iter_mut().enumerate().take(groups) {
                (0..16).for_each(|i| prefetch(source(0).wrapping_add(16 * g + i)));
                *s = [f.salts.eight(x0 + 16 * g as u64), f.salts.eight(x0 + 16 * g as u64 + 8)];
                (0..8).for_each(|i| (b[2 * i], b[2 * i + 1]) = V::split32(s[0][i], s[1][i]));
                chain16(&mut cv[g], &b, f.trees.leaf_lf(0, total));
            }
            for c in 0..ws {
                let (block, first, dst) = (c + f.ns / 8, if u > 8 { 3 } else { u - 3 }, own.as_mut_ptr());
                unsafe { passes(&tw, u, 0, first, source(c), dst, 0, 1 << u) };
                for g in 0..groups {
                    if 16 * g % (1 << gap) == 0 {
                        unsafe { passes(&tw, u, first, u - 3, dst, dst, 16 * g, 1 << gap.min(u)) };
                    }
                    (0..16).for_each(|i| prefetch(source(c + 1).wrapping_add(place(16 * g) + i)));
                    bottom(&tw, u - 3, 2 * g, unsafe { &*(dst.add(place(16 * g)) as *const [V; 16]) }, &mut b);
                    if let Some(s) = salts.get(g) {
                        hankel.add(c, s, &mut b);
                    }
                    if block == total / 8 {
                        index(&mut b, x0 + 16 * g as u64);
                    }
                    chain16(&mut cv[g], &b, f.trees.leaf_lf(block, total));
                }
            }
            for (g, o) in out.chunks_mut(16).enumerate() {
                if total % 8 == 0 && f.trees.index() == 1 {
                    index(&mut b, x0 + 16 * g as u64);
                    chain16(&mut cv[g], &b, f.trees.leaf_lf(total / 8, total));
                }
                o.copy_from_slice(&digests16(&cv[g]));
            }
        });
    }
    out
}
