//! The univariate skip of the zerocheck in the Boolean half (specs/aggregate-inner-proof.md, section 8).
//! For each slot it sums the weighted products of the rows at the 64 points of S and at 64 points of a coset.
//! The extension of a word from S to the coset is a subset convolution over the bits of the byte index.
//! Each weight in `E` multiplies its word through three levels of Karatsuba over bytes.
//! The sums stay unreduced until the end.
use super::lanes::*;
use super::*;
use crate::boolean::simd::*;
use core::ops::Range;
use std::sync::Mutex;

/// The count of limbs in an element of `E`.
const LIMBS: usize = ED;
/// The count of Karatsuba terms for eight byte coefficients: three levels of three terms.
const KT: usize = 27;
/// The count of words in a group.
const GROUP: usize = 4;
/// The most groups in a run, which a thread takes at once so that the sums of a point stay in cache.
const RUN: usize = 3;
/// The rows of the sum that share one weight of the step point `r_t`.
#[derive(Clone)]
enum Word {
    /// The rounds at steps `2 m` and `2 m + 1`, each as (unit, round), or none.
    Chi([Option<(usize, usize)>; 2]),
    /// The generic rows `from..to`, at most 32 of them.
    Gen(usize, usize),
}
/// Up to `GROUP` words and their weights as byte matrices.
struct Group {
    /// The words of the group.
    words: Vec<Word>,
    /// For each Karatsuba term and limb, the multiplication matrix of each word's weight.
    mats: [[[u64; GROUP]; LIMBS]; KT],
}

/// The GFNI matrix that multiplies a byte by `c` in the byte field.
fn mul_matrix(c: u8) -> u64 {
    gfni_matrix(crate::boolean::arr::from_fn(|b| f8_mul(c, 1 << b)))
}
/// Expands eight coefficients into `KT` Karatsuba terms.
/// At each of three levels, digits 0 and 1 take one half and digit 2 takes their sum under `x`.
#[inline(always)]
fn expand<T: Copy>(p: [T; 8], x: impl Fn(T, T) -> T) -> [T; KT] {
    let a: [[T; 3]; 4] =
        crate::boolean::arr::from_fn(|i| [p[2 * i], p[2 * i + 1], x(p[2 * i], p[2 * i + 1])]);
    let b: [[T; 9]; 2] = crate::boolean::arr::from_fn(|i| {
        crate::boolean::arr::from_fn(|k| {
            if k < 3 {
                a[2 * i][k]
            } else if k < 6 {
                a[2 * i + 1][k - 3]
            } else {
                x(a[2 * i][k - 6], a[2 * i + 1][k - 6])
            }
        })
    });
    crate::boolean::arr::from_fn(|k| {
        if k < 9 {
            b[0][k]
        } else if k < 18 {
            b[1][k - 9]
        } else {
            x(b[0][k - 18], b[1][k - 18])
        }
    })
}
/// The matrices that extend planes from S to the coset, by set, low index `lo` and subset `tau`.
/// Sets 0 to 4 carry the factors `DELTA`, and sets 5 to 12 the bytes `1 << (set - 5)`.
fn ext_matrices() -> Vec<[[u64; 8]; 8]> {
    let ext = &*EXT;
    (0..13)
        .map(|set| {
            let cf = if set < 5 { DELTA[set] } else { 1u8 << (set - 5) };
            crate::boolean::arr::from_fn(|lo| {
                crate::boolean::arr::from_fn(|tau| {
                    gfni_matrix(crate::boolean::arr::from_fn(|s| {
                        f8_mul(cf, (0..8).filter(|v| v & tau == tau).fold(0, |a, v| a ^ ext[lo + 8 * v][s]))
                    }))
                })
            })
        })
        .collect()
}
/// Applies the byte matrix at word `T` of `m` to each byte of `d`, with constant 0.
/// The matrix is a broadcast memory operand.
///
/// # Safety
///
/// `m.add(T)` must point to a readable `u64`.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "gfni"))]
#[inline(always)]
unsafe fn aff<const T: usize>(d: V, m: *const u64) -> V {
    // SAFETY: the function's contract makes `m.add(T)` readable. The assembly reads only that word, at byte
    // offset `8 T`.
    unsafe {
        let o: V;
        core::arch::asm!("vgf2p8affineqb {o}, {d}, qword ptr [{m} + {t}]{{1to8}}, 0", o = lateout(zmm_reg) o, d = in(zmm_reg) d, m = in(reg) m, t = const T * 8, options(pure, readonly, nostack, preserves_flags));
        o
    }
}
/// Applies the byte matrix at word `T` of `m` to each byte of `d`, through the intrinsic.
///
/// # Safety
///
/// `m.add(T)` must point to a readable `u64`.
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "gfni")))]
#[inline(always)]
unsafe fn aff<const T: usize>(d: V, m: *const u64) -> V {
    // SAFETY: the function's contract makes `m.add(T)` readable.
    unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(d, _mm512_set1_epi64(*m.add(T) as i64)) }
}
/// Subset convolution of the planes at `d` with the matrices `m`.
/// Output plane `u` sums `m[t]` applied to plane `s` over disjoint `s`, `t` whose union is `u`.
///
/// # Safety
///
/// `d` must point to a readable `Planes`.
#[inline(always)]
unsafe fn conv(d: *const Planes, m: &[u64; 8]) -> Planes {
    // SAFETY: the function's contract makes `*d` readable, and `aff` reads `m[t]` with `t < 8`.
    unsafe {
        let (d, m) = (*d, m.as_ptr());
        macro_rules! a {
            ($s:literal, $t:literal) => {
                aff::<$t>(d[$s], m)
            };
        }
        let o7 = xor(
            xor3(xor3(xor3(a!(0, 7), a!(1, 6), a!(2, 5)), a!(3, 4), a!(4, 3)), a!(5, 2), a!(6, 1)),
            a!(7, 0),
        );
        let o6 = xor(xor3(a!(0, 6), a!(2, 4), a!(4, 2)), a!(6, 0));
        let o5 = xor(xor3(a!(0, 5), a!(1, 4), a!(4, 1)), a!(5, 0));
        let o3 = xor(xor3(a!(0, 3), a!(1, 2), a!(2, 1)), a!(3, 0));
        [a!(0, 0), xor(a!(0, 1), a!(1, 0)), xor(a!(0, 2), a!(2, 0)), o3, xor(a!(0, 4), a!(4, 0)), o5, o6, o7]
    }
}
/// The subset convolution of `conv`, added to the planes `i`.
///
/// # Safety
///
/// `d` must point to a readable `Planes`.
#[inline(always)]
unsafe fn conv_add(i: Planes, d: *const Planes, m: &[u64; 8]) -> Planes {
    // SAFETY: the function's contract makes `*d` readable, and `aff` reads `m[t]` with `t < 8`.
    unsafe {
        let (d, m) = (*d, m.as_ptr());
        macro_rules! a {
            ($s:literal, $t:literal) => {
                aff::<$t>(d[$s], m)
            };
        }
        let o7 = xor3(
            xor3(xor3(xor3(i[7], a!(0, 7), a!(1, 6)), a!(2, 5), a!(3, 4)), a!(4, 3), a!(5, 2)),
            a!(6, 1),
            a!(7, 0),
        );
        let o6 = xor3(xor3(i[6], a!(0, 6), a!(2, 4)), a!(4, 2), a!(6, 0));
        let o5 = xor3(xor3(i[5], a!(0, 5), a!(1, 4)), a!(4, 1), a!(5, 0));
        let o3 = xor3(xor3(i[3], a!(0, 3), a!(1, 2)), a!(2, 1), a!(3, 0));
        [
            xor(i[0], a!(0, 0)),
            xor3(i[1], a!(0, 1), a!(1, 0)),
            xor3(i[2], a!(0, 2), a!(2, 0)),
            o3,
            xor3(i[4], a!(0, 4), a!(4, 0)),
            o5,
            o6,
            o7,
        ]
    }
}
/// An empty assembly statement between the stages of `chi_row`. It keeps each stage's loads inside the stage.
#[inline(always)]
fn fence() {
    // SAFETY: the assembly string is empty, so it runs no instruction.
    unsafe {
        core::arch::asm!("", options(nostack, preserves_flags));
    }
}
/// Returns `mobius` of `a` XOR `b`, with the XOR merged into the transform.
#[inline(always)]
fn mobius_sum(a: Planes, b: Planes) -> Planes {
    let f7 = xor(a[7], b[7]);
    let (f3, f5, f6) = (xor3(f7, a[3], b[3]), xor3(f7, a[5], b[5]), xor3(f7, a[6], b[6]));
    let h = xor3(f3, f5, f7);
    let (f1, f2, f4) =
        (xor3(h, a[1], b[1]), xor3(xor3(f3, f6, f7), a[2], b[2]), xor3(xor3(f5, f6, f7), a[4], b[4]));
    [xor3(xor3(xor3(h, a[0], b[0]), f1, f2), f4, f6), f1, f2, f3, f4, f5, f6, f7]
}
/// Writes the two products of one row of five lanes at `d`, summed and added to `*add`, at eight coset
/// points. Plane `i` of the result goes to `out + i * stride`.
///
/// # Safety
///
/// `d` must point to five readable `Planes` and `add` to one.
/// `tmp` and `tmp + 1` must be writable `Planes` that overlap none of the others.
/// `out + i * stride` must be writable and aligned to 64 bytes for `i < 8`.
#[inline(never)]
unsafe fn chi_row(
    d: *const Planes,
    m: &[[u64; 8]; 13],
    add: *const Planes,
    out: *mut V,
    stride: usize,
    tmp: *mut Planes,
) {
    // SAFETY: the function's contract covers each pointer.
    // Offsets reach at most 4 on `d`, 1 on `tmp` and `7 * stride` on `out`.
    unsafe {
        let d2 = conv(d.add(2), &m[2]);
        fence();
        *tmp = mobius(conv_add(d2, d.add(4), &m[4]));
        fence();
        let d1 = conv(d.add(1), &m[1]);
        *tmp.add(1) = mobius_sum(d1, d2);
        fence();
        let d0 = conv(d, &m[0]);
        let p4 = mobius_sum(d0, d1);
        let q: Planes = crate::boolean::arr::from_fn(|i| f8mul(p4[i], (*tmp.add(1))[i]));
        fence();
        let p2 = mobius(conv_add(d0, d.add(3), &m[3]));
        for i in 0..8 {
            *out.add(i * stride) = xor3(q[i], f8mul(p2[i], (*tmp)[i]), (*add)[i]);
        }
    }
}
/// Adds the product of the two factors of one generic product, extended by `ma` and `mb`, at eight coset
/// points. The factors are the planes at `d` and `d + 1`, and plane `i` goes to `out + i * stride`.
///
/// # Safety
///
/// `d` must point to two readable `Planes`.
/// `out + i * stride` must be readable, writable and aligned to 64 bytes for `i < 8`.
#[inline(never)]
unsafe fn gen_prod(d: *const Planes, ma: &[u64; 8], mb: &[u64; 8], out: *mut V, stride: usize) {
    // SAFETY: the function's contract covers each pointer; offsets reach 1 on `d` and `7 * stride` on `out`.
    unsafe {
        let a = mobius(conv(d, ma));
        let b = mobius(conv(d.add(1), mb));
        for i in 0..8 {
            let o = out.add(i * stride);
            *o = xor(*o, f8mul(a[i], b[i]));
        }
    }
}
/// A thread's working memory for one line.
#[repr(C, align(64))]
struct Scratch {
    /// The states that the runner steps through.
    tmp: Tmp,
    /// The 25 lanes of a round as planes.
    lanes: [Planes; 25],
    /// Spare planes for the rows on the coset.
    sp: [Planes; 5],
    /// The planes of each entry, for the words of a run: a point of the coset, or an entry of `Points` on S.
    q: [Padded; 64],
    /// The unreduced Karatsuba sums of each entry of `q`.
    acc: [[[V; LIMBS]; KT]; 64],
}
/// A thread's pooled buffer that holds one `Scratch`.
struct Held(Buf<u8>);
impl Held {
    fn new() -> Held {
        Held(Buf::pooled(size_of::<Scratch>()))
    }
    /// The buffer as a `Scratch`.
    fn scratch(&mut self) -> &mut Scratch {
        // SAFETY: the buffer has the size of a `Scratch` and at least its alignment.
        // A `Scratch` holds vectors alone, so any bits are valid.
        // The result borrows `self` mutably, so it is the one reference to the buffer.
        unsafe { &mut *(self.0.as_mut_ptr() as *mut Scratch) }
    }
}
/// The planes of one entry for a run, padded so that neighbouring entries fall in different cache sets.
#[repr(C, align(64))]
struct Padded {
    /// The planes of each word, by group of the run and word of the group.
    w: [[Planes; GROUP]; RUN],
    _pad: V,
}

/// Builds the groups of words with their weights, and the runs of groups that threads take.
/// Generic rows come first, one group to a run, then rounds in runs of `RUN` groups.
/// The last groups of rounds go one at a time, so that the threads end together.
fn plan(s: &Slots, r_t: &[E]) -> (Vec<Group>, Vec<Range<usize>>) {
    let c = s.circuit();
    let eq = eq_table_scaled(&r_t[1..], E::ONE + r_t[0]);
    let mut chi = vec![[None; 2]; eq.len()];
    for (i, u) in c.units.iter().enumerate() {
        for r in 0..u.rc.len() {
            let t = u.t0 + r;
            assert!(chi[t >> 1][t & 1].is_none());
            chi[t >> 1][t & 1] = Some((i, r));
        }
    }
    let mut words: Vec<(Word, E)> = chi
        .iter()
        .enumerate()
        .filter(|(_, s)| s[0].is_some() || s[1].is_some())
        .map(|(m, s)| (Word::Chi(*s), eq[m]))
        .collect();
    let chi = words.len() / GROUP;
    for (m, live) in s.live().chunks(2).enumerate() {
        if live.iter().any(|x| *x != 0) {
            words.push((Word::Gen(32 * m, c.gen_rows.len().min(32 * m + 32)), eq[m] * E::Y));
        }
    }
    let mt = &MUL[..];
    let group = |words: &[(Word, E)]| {
        let mut mats = [[[0u64; GROUP]; LIMBS]; KT];
        for (k, word) in words.iter().enumerate() {
            for l in 0..LIMBS {
                let e = expand(phi_inv(K(word.1.0[l])).to_le_bytes(), |a, b| a ^ b);
                for x in 0..KT {
                    mats[x][l][k] = mt[e[x] as usize];
                }
            }
        }
        Group { words: words.iter().map(|w| w.0.clone()).collect(), mats }
    };
    let groups: Vec<Group> = words.par_chunks(GROUP).with_min_len(16).map(group).collect();
    let long = chi.saturating_sub(2 * rayon::current_num_threads()) / RUN * RUN;
    let one = |g: usize| g..g + 1;
    let runs = (chi..groups.len())
        .map(one)
        .chain((0..long).step_by(RUN).map(|g| g..g + RUN))
        .chain((long..chi).map(one));
    let runs = runs.collect();
    (groups, runs)
}
/// Matrices that send each Karatsuba term to the eight bytes of its value in `K`.
static FIN: LazyLock<Vec<[u64; 8]>> = LazyLock::new(fin_matrices);
/// The multiplication matrix of each byte.
static MUL: LazyLock<Vec<u64>> = LazyLock::new(|| (0..=255).map(mul_matrix).collect());
/// Builds `FIN` from the tower elements `t1`, `t2` and `t3` of section 8.
fn fin_matrices() -> Vec<[u64; 8]> {
    let t = [BASES.tower[8], BASES.tower[16], BASES.tower[32]];
    (0..KT)
        .map(|x| {
            let ck = (0..3).fold(K::ONE, |a, i| {
                a * match x / 3usize.pow(i as u32) % 3 {
                    0 => K::ONE + t[i],
                    1 => t[i] + t[i].sqr(),
                    _ => t[i],
                }
            });
            crate::boolean::arr::from_fn(|q| {
                gfni_matrix(crate::boolean::arr::from_fn(|b| ((ck * f8_to_k(1 << b)).0 >> (8 * q)) as u8))
            })
        })
        .collect()
}
/// Reduces the Karatsuba sums of one point to values in `E`, as eight vectors of eight.
#[inline(never)]
fn finalize(a: &[[V; LIMBS]; KT], fin: &[[u64; 8]]) -> [E8; 8] {
    let mut e = [E8::zero(); 8];
    for k in 0..LIMBS {
        let mut o = [zero(); 8];
        for x in 0..KT {
            let (v, f) = (a[x][k], &fin[x]);
            for q in 0..8 {
                o[q] = xor(o[q], affine(v, f[q]));
            }
        }
        let o = p2w(o);
        for g in 0..8 {
            e[g].0[k] = o[g];
        }
    }
    e
}
/// Turns eight bit vectors, vector `k` holding bit `k` of each byte value, into byte vectors.
/// Output `c` goes to `out + c * stride`.
///
/// # Safety
///
/// `out + c * stride` must be writable and aligned to 64 bytes for `c < 8`.
#[inline(always)]
unsafe fn gather_bits(x: [V; 8], out: *mut V, stride: usize) {
    // SAFETY: the function's contract covers the writes at `out + c * stride` for `c < 8`.
    unsafe {
        let v = p2w([x[7], x[6], x[5], x[4], x[3], x[2], x[1], x[0]]);
        for c in 0..8 {
            *out.add(c * stride) = transpose_bits_rev(v[c]);
        }
    }
}
/// Runs one Keccak round on the states `s` of eight slots with round constant `rc`.
/// It writes the four planes of the round's products on S.
///
/// # Safety
///
/// `out + y + c * stride` must be writable and aligned to 64 bytes for `y < 4` and `c < 8`.
#[inline(never)]
unsafe fn chi_on_s(s: &mut [V; 25], rc: V, out: *mut V, stride: usize) {
    // SAFETY: the function's contract covers the writes, which `gather_bits` makes at `out + y + c * stride`.
    unsafe {
        let b = keccak::linear8(s);
        let z = zero();
        // Mask 0xD2 is the chi map `a XOR (NOT b AND c)`.
        for y in 0..5 {
            for x in 0..5 {
                s[5 * y + x] = _mm512_ternarylogic_epi64::<0xD2>(
                    b[5 * y + x],
                    b[5 * y + (x + 1) % 5],
                    b[5 * y + (x + 2) % 5],
                );
            }
        }
        s[0] = xor(s[0], rc);
        // Mask 0x6A is `(p AND q) XOR r`.
        let ax = |p: V, q: V, r: V| _mm512_ternarylogic_epi64::<0x6A>(p, q, r);
        let an = |p: V, q: V| _mm512_and_si512(p, q);
        let row = |y: usize| {
            let b = &b[5 * y..];
            [an(b[1], b[2]), an(b[2], b[3]), ax(b[3], b[4], b[1]), an(b[4], b[0]), an(b[0], b[1])]
        };
        let u = row(4);
        let (t, u34) = (row(0), xor(u[3], u[4]));
        gather_bits(
            [
                xor(t[0], u[3]),
                xor(t[1], u34),
                xor(t[2], u[4]),
                xor(t[3], u[3]),
                xor(t[4], u34),
                xor(u[0], u[4]),
                u[1],
                u[2],
            ],
            out,
            stride,
        );
        let t = row(1);
        gather_bits(
            [t[0], t[1], t[2], xor(t[3], u[0]), xor(t[4], u[1]), u[2], u[3], u[4]],
            out.add(1),
            stride,
        );
        for y in 2..4 {
            let t = row(y);
            gather_bits([t[0], t[1], t[2], t[3], t[4], z, z, z], out.add(y), stride);
        }
    }
}
/// The distance in vectors between the planes of neighbouring entries of `Scratch::q`.
const ST: usize = 8 * GROUP * RUN + 1;
/// Both factors of product `h` of generic row `g`, or `None` if one is empty, since then the product adds
/// nothing.
#[inline(always)]
fn product(c: &Circuit, b: &Batch, g: usize, h: usize) -> Option<[Words; 2]> {
    b.fetch(g, 2 * h);
    b.fetch(g, 2 * h + 1);
    if (0..2).any(|k| is_zero(factor(&c.gen_rows[g], 2 * h + k))) {
        return None;
    }
    Some([b.factor(g, 2 * h), b.factor(g, 2 * h + 1)])
}
/// Writes the planes of word `k` of a run at the points on S.
fn word_on_s(c: &Circuit, b: &Batch, word: &Word, k: usize, s: &mut Scratch, run: &mut Runner) {
    assert!(k < GROUP * RUN);
    match word {
        Word::Chi(sl) => {
            for (h, x) in sl.iter().enumerate() {
                let Some((unit, round)) = *x else {
                    s.q.iter_mut().for_each(|q| q.w.as_flattened_mut()[k][4 * h..4 * h + 4].fill(zero()));
                    continue;
                };
                let (rc, st) = (splat(c.units[unit].rc[round]), run.state(b, unit, round));
                let q = core::ptr::addr_of_mut!(s.q).cast::<V>();
                for g in 0..b.live() {
                    let rc = _mm512_and_si512(rc, b.carries(g));
                    // SAFETY: with `g < 8` and `k < GROUP * RUN`, the writes are planes `4 h` to `4 h + 3` of
                    // word `k` at the entries `8 g` to `8 g + 7`, inside `s.q`.
                    unsafe { chi_on_s(&mut st[g], rc, q.add(8 * g * ST + 8 * k + 4 * h), ST) }
                }
            }
        }
        Word::Gen(from, to) => {
            let q = core::ptr::addr_of_mut!(s.q).cast::<V>();
            for p in 0..8 {
                let mut x = [[zero(); 8]; 8];
                for (j, row) in (from + 4 * p..(*to).min(from + 4 * p + 4)).enumerate() {
                    for h in 0..2 {
                        if let Some([e, f]) = product(c, b, row, h) {
                            for g in 0..8 {
                                x[g][2 * j + h] = _mm512_and_si512(e[g], f[g]);
                            }
                        }
                    }
                }
                for g in 0..b.live() {
                    // SAFETY: with `g < 8` and `k < GROUP * RUN`, the writes are plane `p` of word `k`
                    // at the entries `8 g` to `8 g + 7`, inside `s.q`.
                    unsafe { gather_bits(x[g], q.add(8 * g * ST + 8 * k + p), ST) }
                }
            }
        }
    }
}
/// Writes the planes of word `k` of a run at the 64 points of the coset.
fn word_on_coset(c: &Circuit, b: &Batch, word: &Word, k: usize, s: &mut Scratch, run: &mut Runner) {
    /// The extension matrices, by low index `lo` first.
    static EM: LazyLock<Vec<[[u64; 8]; 13]>> = LazyLock::new(|| {
        let em = ext_matrices();
        (0..8).map(|lo| crate::boolean::arr::from_fn(|s| em[s][lo])).collect()
    });
    assert!(k < GROUP * RUN);
    let (em, zeros) = (&EM[..], [zero(); 8]);
    match word {
        Word::Chi(sl) => {
            let (e0, e1) = (mul_matrix(SPREAD.0), mul_matrix(SPREAD.1));
            for (h, x) in sl.iter().enumerate() {
                let Some((unit, round)) = *x else {
                    s.q.iter_mut().for_each(|q| q.w.as_flattened_mut()[k][4 * h..4 * h + 4].fill(zero()));
                    continue;
                };
                run.step(b, unit, round, &mut s.tmp);
                for l in 0..25 {
                    s.lanes[l] = mobius(w2p(crate::boolean::arr::from_fn(|g| s.tmp[g][l])));
                }
                let (d, sp): (_, &mut [Planes; 5]) = (s.lanes.as_ptr(), &mut s.sp);
                let sp = sp.as_mut_ptr();
                let q = core::ptr::addr_of_mut!(s.q).cast::<V>();
                // SAFETY: `sp` has five entries. A row reads five of the 25 lanes, five of the 13 sets of `m`
                // and its summand, which is `zeros`, `sp[3]` or `sp[4]`. It uses `sp[0]` and `sp[1]`. It
                // writes `sp[2]`, or planes `4 h` to `4 h + 3` of word `k` at the entries `8 lo` to
                // `8 lo + 7`. The loop reads `sp[2]` and writes `sp[3]` and `sp[4]`.
                unsafe {
                    for lo in 0..8 {
                        let (m, q) = (&em[lo], q.add(8 * lo * ST + 8 * k + 4 * h));
                        chi_row(d.add(20), m, &zeros, sp.add(2) as *mut V, 1, sp);
                        for i in 0..8 {
                            let v = (*sp.add(2))[i];
                            (*sp.add(3))[i] = affine(v, e0);
                            (*sp.add(4))[i] = affine(v, e1);
                        }
                        chi_row(d, m, sp.add(3), q, ST, sp);
                        chi_row(d.add(5), m, sp.add(4), q.add(1), ST, sp);
                        chi_row(d.add(10), m, &zeros, q.add(2), ST, sp);
                        chi_row(d.add(15), m, &zeros, q.add(3), ST, sp);
                    }
                }
            }
        }
        Word::Gen(from, to) => {
            s.q.iter_mut().for_each(|q| q.w.as_flattened_mut()[k] = zeros);
            let q = core::ptr::addr_of_mut!(s.q).cast::<V>();
            for (j, row) in (*from..*to).enumerate() {
                for h in 0..2 {
                    let Some(x) = product(c, b, row, h) else { continue };
                    let d = [mobius(w2p(x[0])), mobius(w2p(x[1]))];
                    for lo in 0..8 {
                        let (ma, mb) = (&em[lo][5 + 2 * (j & 3) + h], &em[lo][5]);
                        // SAFETY: `d` holds two `Planes`. The writes are plane `(j >> 2) & 7` of word `k`
                        // at the entries `8 lo` to `8 lo + 7`, inside `s.q`.
                        unsafe {
                            gen_prod(d.as_ptr(), ma, mb, q.add(8 * lo * ST + 8 * k + ((j >> 2) & 7)), ST)
                        }
                    }
                }
            }
        }
    }
}
/// The table of one batch. On the coset, entry `x` holds point `x` of the 64 slots; `on_s` gives S's layout.
type Points = [[E8; 8]; 64];
/// For each slot, the sum over its rows of the weighted products, on S and on the coset.
pub struct Skip {
    /// The table on S in its first half, and on the coset in its second.
    tab: Buf<Points>,
}
impl Skip {
    /// Computes the table for the slots `s` at the step point `r_t`.
    pub(crate) fn new(s: &Slots, r_t: &[E]) -> Skip {
        assert!(SPREAD == (0x20, 0x08) && f8_mul(DELTA[1], DELTA[1]) == 4);
        let (c, batches) = (s.circuit(), 1usize << (s.n() - 6));
        let (groups, runs) = plan(s, r_t);
        // Batches in a zero tail give zeros. Batches in a uniform tail are equal, so only the last is
        // computed.
        let (head, last) = match s.tail().pad() {
            Some((head, last)) => (head, (!s.tail().zero_tail()).then_some(last)),
            None => (batches, None),
        };
        let list: Vec<usize> = (0..head).chain(last).collect();
        let mut tab = Buf::<Points>::pooled_zeroed(2 * batches);
        let to: Vec<Mutex<&mut [E8; 8]>> = tab.as_flattened_mut().iter_mut().map(Mutex::new).collect();
        // Line `2 x` is batch `list[x]` on S, and line `2 x + 1` is the same batch on the coset.
        let of = |line: usize| (s.batch(list[line / 2]), line % 2 == 1);
        let points = |b: &Batch, coset: bool| if coset { 64 } else { 8 * b.live() };
        teams(
            2 * list.len(),
            runs.len(),
            || (Held::new(), Runner::new()),
            |(buf, run), line, item, first| {
                let ((b, coset), x) = (of(line), buf.scratch());
                let groups = &groups[runs[item].clone()];
                for (at, k) in (0..groups.len()).flat_map(|at| (0..GROUP).map(move |k| (at, k))) {
                    match groups[at].words.get(k) {
                        Some(word) if coset => word_on_coset(c, &b, word, GROUP * at + k, x, run),
                        Some(word) => word_on_s(c, &b, word, GROUP * at + k, x, run),
                        None => x.q.iter_mut().for_each(|q| q.w[at][k] = [zero(); 8]),
                    }
                }
                for i in 0..points(&b, coset) {
                    for (at, g) in groups.iter().enumerate() {
                        outer(&x.q[i].w[at], &g.mats, &mut x.acc[i], first && at == 0);
                    }
                }
            },
            |(buf, _), line| {
                let ((b, coset), x) = (of(line), buf.scratch());
                let to = &to[64 * (coset as usize * batches + list[line / 2])..];
                // Threads that finish together start at different points.
                let (count, start) = (points(&b, coset), 5 * rayon::current_thread_index().unwrap_or(0));
                for i in (0..count).map(|i| (start + i) % count) {
                    let sum = finalize(&x.acc[i], &FIN);
                    let mut to = to[if coset { (i >> 3) + 8 * (i & 7) } else { i }].lock().unwrap();
                    to.iter_mut().zip(sum).for_each(|(o, e)| *o = o.add(e));
                }
            },
        );
        drop(to);
        if let Some(last) = last {
            for half in tab.chunks_mut(batches) {
                let (to, from) = half.split_at_mut(last);
                to[head..].par_iter_mut().for_each(|x| *x = from[0]);
            }
        }
        Skip { tab }
    }
    /// On S, `[g][c][k]` lane `l` is slot `8 g + 2 (l >> 1) + (c >> 2)`, point `(l & 1) + 2 k + 16 (c & 3)`.
    fn on_s(&self) -> &[[[E8; 8]; 8]] {
        self.tab[..self.tab.len() / 2].as_flattened().as_chunks().0
    }
    /// The table on the coset, one `Points` for each batch.
    fn on_coset(&self) -> &[Points] {
        &self.tab[self.tab.len() / 2..]
    }
    /// The sums over the slots with weights `eq(r_out, j)`, at the 64 points of S and at the 64 of the coset.
    pub fn over_instances(&self, r_out: &[E]) -> ([E; 64], Vec<E>) {
        let (lo, hi) = (eq_table(&r_out[..3]), eq_table(&r_out[3..]));
        let pairs: [E8; 2] = crate::boolean::arr::from_fn(|e| {
            E8::from_slice(&crate::boolean::arr::from_fn::<E, 8, _>(|l| lo[2 * (l >> 1) + e]))
        });
        let lo = E8::from_slice(&lo);
        let acc = (self.on_s().par_chunks(8).zip(self.on_coset()))
            .zip(hi.par_chunks(8))
            .map(|((t, u), h)| {
                let w: Vec<[E8; 3]> =
                    h.iter().map(|h| [pairs[0], pairs[1], lo].map(|l| l.mul(E8::splat(*h)))).collect();
                let sum = |x: usize| {
                    let mut a = Acc8::new();
                    for g in 0..8 {
                        if x < 32 {
                            (0..2).for_each(|e| a.add_prod(t[g][4 * e + (x >> 3)][x & 7], w[g][e]))
                        } else {
                            a.add_prod(u[x - 32][g], w[g][2])
                        }
                    }
                    a.reduce()
                };
                (0..96).map(sum).collect::<Vec<E8>>()
            })
            .reduce(|| vec![E8::zero(); 96], |a, b| a.iter().zip(&b).map(|(x, y)| x.add(*y)).collect());
        let on_s = crate::boolean::arr::from_fn(|s| {
            let v = acc[s >> 1].to_array();
            (0..4).map(|m| v[2 * m + (s & 1)]).sum()
        });
        (on_s, acc[32..].iter().map(|x| x.hsum()).collect())
    }
    /// The sum at `rho` for each slot, where `lag` holds the weights of S at `rho`.
    /// The values on the coset add their part through the weights of `lag_coset`.
    pub fn at(&self, rho: E, lag: &[E; 64]) -> Vec<E> {
        let mu = lag_coset(rho);
        let weight = |s: usize| lag[s] + mu.iter().zip(&*EXT).map(|(m, e)| *m * f8_to_k(e[s])).sum();
        let mut out = self.over_bits(&crate::boolean::arr::from_fn(weight));
        out.par_chunks_mut(64).zip(self.on_coset()).for_each(|(o, v)| {
            for (g, o) in o.chunks_mut(8).enumerate() {
                let mut a = Acc8::new();
                mu.iter().zip(v).for_each(|(m, v)| a.add_prod(v[g], E8::splat(*m)));
                o.iter_mut().zip(a.reduce().to_array()).for_each(|(o, x)| *o += x);
            }
        });
        out
    }
    /// The sum over S of `lag` times the table, for each slot.
    pub fn over_bits(&self, lag: &[E; 64]) -> Vec<E> {
        let w: Vec<E8> = (0..32)
            .map(|x| E8::from_slice(&crate::boolean::arr::from_fn::<E, 8, _>(|l| lag[2 * x + (l & 1)])))
            .collect();
        self.on_s()
            .par_iter()
            .flat_map_iter(|t| {
                let v: [[E; 8]; 2] = crate::boolean::arr::from_fn(|e| {
                    let mut a = Acc8::new();
                    for x in 0..32 {
                        a.add_prod(t[4 * e + (x >> 3)][x & 7], w[x]);
                    }
                    a.reduce().to_array()
                });
                (0..8).map(move |i| v[i & 1][i & !1] + v[i & 1][i | 1])
            })
            .collect()
    }
}
/// Adds the products of four words' planes `d` with their matrices `m` to `acc`, one limb at a time.
/// If `first` is set, it writes the sums in place of adding them.
#[inline(always)]
fn term(d: [V; GROUP], m: &[[u64; GROUP]; LIMBS], acc: &mut [V; LIMBS], first: bool) {
    for l in 0..LIMBS {
        let (a, b, c, e) =
            (affine(d[0], m[l][0]), affine(d[1], m[l][1]), affine(d[2], m[l][2]), affine(d[3], m[l][3]));
        acc[l] = if first { xor(xor3(a, b, c), e) } else { xor3(xor3(acc[l], a, b), c, e) };
    }
}
/// Adds the nine Karatsuba terms of one level, from the four planes `p`, to the sums at `acc`.
///
/// # Safety
///
/// `m` must point to nine readable entries.
/// `acc` must point to nine writable entries that no other reference holds.
#[inline(always)]
unsafe fn nine(p: [[V; GROUP]; 4], m: *const [[u64; GROUP]; LIMBS], acc: *mut [V; LIMBS], first: bool) {
    // SAFETY: the function's contract covers offsets 0 to 8 of `m` and `acc`.
    unsafe {
        let x = |a: [V; GROUP], b: [V; GROUP]| -> [V; GROUP] {
            crate::boolean::arr::from_fn(|k| xor(a[k], b[k]))
        };
        let t = |i: usize, d: [V; GROUP]| term(d, &*m.add(i), &mut *acc.add(i), first);
        t(0, p[0]);
        t(1, p[1]);
        t(3, p[2]);
        t(4, p[3]);
        t(2, x(p[0], p[1]));
        t(5, x(p[2], p[3]));
        let (u, v) = (x(p[0], p[2]), x(p[1], p[3]));
        t(6, u);
        t(7, v);
        t(8, x(u, v));
    }
}
/// Adds the `KT` Karatsuba terms of a group's planes `q` to the sums at `acc`; if `FIRST` is set, writes
/// them.
///
/// # Safety
///
/// `m` must point to `KT` readable entries.
/// `acc` must point to `KT` writable entries that no other reference holds.
#[inline(never)]
unsafe fn outer_in<const FIRST: bool>(
    q: &[Planes; GROUP],
    m: *const [[u64; GROUP]; LIMBS],
    acc: *mut [V; LIMBS],
) {
    // SAFETY: the function's contract covers offsets up to 26.
    // Each `nine` takes nine entries from offset 0, 9 or 18.
    unsafe {
        for h in 0..2 {
            nine(
                crate::boolean::arr::from_fn(|i| crate::boolean::arr::from_fn(|k| q[k][4 * h + i])),
                m.add(9 * h),
                acc.add(9 * h),
                FIRST,
            );
        }
        nine(
            crate::boolean::arr::from_fn(|i| crate::boolean::arr::from_fn(|k| xor(q[k][i], q[k][4 + i]))),
            m.add(18),
            acc.add(18),
            FIRST,
        );
    }
}
/// Adds a group's terms at one point to the point's sums, or writes them for the first group.
#[inline(always)]
fn outer(q: &[Planes; GROUP], mats: &[[[u64; GROUP]; LIMBS]; KT], acc: &mut [[V; LIMBS]; KT], first: bool) {
    // SAFETY: `mats` and `acc` are arrays of `KT` entries, and `acc` is a unique borrow.
    unsafe {
        if first {
            outer_in::<true>(q, mats.as_ptr(), acc.as_mut_ptr())
        } else {
            outer_in::<false>(q, mats.as_ptr(), acc.as_mut_ptr())
        }
    }
}
