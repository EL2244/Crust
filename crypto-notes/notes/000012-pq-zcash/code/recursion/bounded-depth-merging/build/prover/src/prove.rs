//! The prover.
use crate::block::*;
use crate::circuit::*;
use crate::fast::{F8, W8};
use crate::field::*;
use crate::hash::*;
use crate::pcs::*;
use crate::verify::*;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::sync::OnceLock;
use std::time::Instant;
pub struct Ch<'a> {
    pub c: Cx,
    pub tr: Tr,
    pub p: Vec<u64>,
    pub replay: &'a [u64],
    pub att: u64,
}
#[doc(hidden)]
/// Test hooks: explicit masks, challenges replayed from another proof, and internals.
#[derive(Default)]
pub struct Dbg {
    /// plain shapes: attempt i takes the least nonces from i 2^40
    pub att: u64,
    pub tape: Vec<u64>,
    pub rnd: Option<(Vec<u64>, Vec<F>)>,
    pub replay: Vec<u64>,
    pub pads: Vec<(usize, usize, F)>,
    pub s_off: usize,
    pub mw: Vec<F>,
    pub comb: Vec<F>,
    pub astar: F,
    pub inner: F,
    pub l3: F,
    pub f: Vec<F>,
    pub xs: Vec<u64>,
    pub cols: Vec<Vec<u64>>,
    pub open0: (usize, usize),
}
impl Ch<'_> {
    pub fn words(&mut self, w: &[u64]) {
        let o = self.p.len();
        self.p.extend(w);
        self.tr.fresh(&mut self.c, self.replay.get(o..o + w.len()).unwrap_or(w));
    }
    pub fn send(&mut self, e: &[F]) -> F {
        self.words(&e.iter().flat_map(|x| x.0).collect::<Vec<_>>());
        self.tr.chal().v
    }
}
pub struct Skip {
    ix: Vec<[u8; 16]>,
    gp: [u64; 8],
    lag: [u64; 64],
    inv: Vec<[u64; 64]>,
    pub fb: Vec<[F; 64]>,
}
pub fn skip() -> &'static Skip {
    static S: OnceLock<Skip> = OnceLock::new();
    S.get_or_init(|| {
        let pw = |g: u64| {
            let mut p = [1u64; 9];
            for i in 1..9 {
                p[i] = kmul(p[i - 1], g);
            }
            p
        };
        let gp = (2..256).map(|x| pw(omega(x))).find(|p| p[8] ^ p[4] ^ p[3] ^ p[1] ^ 1 == 0).unwrap();
        let co: std::collections::HashMap<u64, u8> =
            (0..256usize).map(|v| ((0..8).fold(0, |s, p| if v >> p & 1 == 1 { s ^ gp[p] } else { s }), v as u8)).collect();
        let lag: [u64; 64] = std::array::from_fn(|i| kinv(omega(64 + i as u64)));
        let ix = (0..512)
            .map(|o| {
                std::array::from_fn(|g| {
                    (16 * g + (0..4).fold(0, |s, u| s | ((co[&lag[(o / 8) ^ (4 * g + u)]] >> (o % 8) & 1) as usize) << u)) as u8
                })
            })
            .collect();
        let inv = (0..64)
            .map(|z| {
                let w = omega(64 + z);
                let mut q = [0u64; 64];
                q[63] = 1;
                for k in (1..64).rev() {
                    q[k - 1] = kmul(w, q[k]) ^ [1, 4, 16].contains(&k) as u64;
                }
                q
            })
            .collect();
        let fb = (0..192)
            .map(|i| {
                let mut e = F::ZERO;
                e.0[i / 64] = 1 << (i % 64);
                let mut o = [e; 64];
                for j in 1..64 {
                    o[j] = o[j - 1].sq();
                }
                o
            })
            .collect();
        Skip { ix, gp: gp[..8].try_into().unwrap(), lag, inv, fb }
    })
}
const GF: bool = cfg!(all(target_feature = "gfni", target_feature = "vpclmulqdq", target_feature = "avx512vbmi"));
#[inline(always)]
unsafe fn tr8(v: V) -> V {
    _mm512_permutexvar_epi8(std::mem::transmute::<[u8; 64], V>(std::array::from_fn(|i| (i % 8 * 8 + i / 8) as u8)), v)
}
/// byte matrices of the F2-linear map bit i -> img[i] (64 bits)
fn mats8(img: &[F]) -> [V; 24] {
    unsafe {
        let (p, ix) =
            (F8::pack(img), std::mem::transmute::<[u8; 64], V>(std::array::from_fn(|i| ((7 - i % 8) * 8 + i / 8) as u8)));
        std::array::from_fn(|i| {
            _mm512_gf2p8affine_epi64_epi8::<0>(
                _mm512_set1_epi64(0x0102040810204080),
                _mm512_permutexvar_epi8(ix, p[i / 3].0[i % 3]),
            )
        })
    }
}
/// o += image of 8 words given by their byte columns x(k); o is byte-transposed too
#[inline(always)]
unsafe fn lin8(o: &mut [V; 3], m: &[V; 24], x: impl Fn(usize) -> V) {
    for k in (0..8).step_by(2) {
        let (a, b) = (x(k), x(k + 1));
        for l in 0..3 {
            o[l] = _mm512_ternarylogic_epi64(
                o[l],
                _mm512_gf2p8affine_epi64_epi8::<0>(a, m[3 * k + l]),
                _mm512_gf2p8affine_epi64_epi8::<0>(b, m[3 * k + 3 + l]),
                0x96,
            );
        }
    }
}
type T8 = [F8; 3];
/// round-b message of one word group in 8 blocks
#[inline(always)]
unsafe fn gmsg8(c: &[T8], b: usize, e: F8, s: &mut [W8; 2]) {
    let z = _mm512_setzero_si512();
    let mut t = [[z; 6]; 2];
    for (i, p) in c.chunks_exact(2).enumerate() {
        let n = (i << (b + 1)) as i64;
        let (l, h) = (_mm512_set1_epi64(n), _mm512_set1_epi64(64 - n));
        let u = p[0][0].mul(p[0][1]).add(p[0][2]);
        for k in 0..3 {
            t[0][k] = _mm512_xor_si512(t[0][k], _mm512_sllv_epi64(u.0[k], l));
            t[0][3 + k] = _mm512_xor_si512(t[0][3 + k], _mm512_srlv_epi64(u.0[k], h));
        }
        let u = p[0][0].add(p[1][0]).mul(p[0][1].add(p[1][1]));
        for k in 0..3 {
            t[1][k] = _mm512_xor_si512(t[1][k], _mm512_sllv_epi64(u.0[k], l));
            t[1][3 + k] = _mm512_xor_si512(t[1][3 + k], _mm512_srlv_epi64(u.0[k], h));
        }
    }
    for j in 0..2 {
        s[j].fma(
            W8(std::array::from_fn(|k| {
                if k < 3 {
                    _mm512_unpacklo_epi64(t[j][k], t[j][3 + k])
                } else {
                    _mm512_unpackhi_epi64(t[j][k - 3], t[j][k])
                }
            }))
            .red(),
            e,
        );
    }
}
fn w2(s: [W8; 2]) -> Vec<Wide> {
    s.iter().map(|w| w.sum().widek(1)).collect()
}
/// (a, b, ab) after the skip round and the folds at xz, straight from the byte-transposed bits, and their message
fn from_bits(ab: &[u64], lz: &[F], xz: &[F], e8: &[F8], v: &mut [T8]) -> Vec<Wide> {
    let b = xz.len();
    let m: Vec<[V; 24]> = eq_table(xz, F::ONE).iter().map(|e| mats8(&lz.iter().map(|y| *y * *e).collect::<Vec<_>>())).collect();
    v.par_chunks_mut(64 >> b)
        .enumerate()
        .with_min_len(3)
        .fold(
            || [W8::zero(); 2],
            |mut s, (gi, c)| unsafe {
                let o = ab[gi / 3 * 2 * RW * 8..][..2 * RW * 8].as_ptr().add(512 * (gi % 3));
                let bc = |p: *const u64, k: usize| _mm512_set1_epi64(*p.add(k) as i64);
                for (j, e) in c.iter_mut().enumerate() {
                    let mut u = [[_mm512_setzero_si512(); 3]; 3];
                    for (i, m) in m.iter().enumerate() {
                        let p = o.add(8 * ((j << b) + i));
                        let q = p.add(8 * RW);
                        lin8(&mut u[0], m, |k| bc(p, k));
                        lin8(&mut u[1], m, |k| bc(q, k));
                        lin8(&mut u[2], m, |k| _mm512_and_si512(bc(p, k), bc(q, k)));
                    }
                    for k in 0..3 {
                        e[k] = F8([tr8(u[k][0]), tr8(u[k][1]), tr8(u[k][2])]);
                    }
                }
                gmsg8(c, b, e8[gi], &mut s);
                s
            },
        )
        .map(w2)
        .reduce_with(wsum)
        .unwrap()
}
/// sums that give the messages of rounds 0 and 1; the weight X^(4i) of a quad rides on the maps of a and ab
fn first2(ab: &mut [u64], lz: &[F], e8: &[F8]) -> Vec<F> {
    let m: Vec<[V; 24]> = (0..16).map(|i| mats8(&lz.iter().map(|y| y.mulk(1 << (4 * i))).collect::<Vec<_>>())).collect();
    ab.par_chunks_mut(2 * RW * 8)
        .zip(e8.par_chunks(3))
        .fold(
            || [W8::zero(); 8],
            |mut s, (o, e)| unsafe {
                for c in o.chunks_exact_mut(8) {
                    _mm512_storeu_si512(c.as_mut_ptr() as _, tr8(_mm512_loadu_si512(c.as_ptr() as _)));
                }
                let bc = |p: *const u64, k: usize| _mm512_set1_epi64(*p.add(k) as i64);
                let z = _mm512_setzero_si512();
                for q in 0..3 {
                    let (mut t, mut c, mut v) = ([W8::zero(); 8], [[z; 3]; 4], [[F8::zero(); 2]; 4]);
                    for j in 0..64 {
                        let p = o.as_ptr().add(512 * q + 8 * j);
                        let r = p.add(8 * RW);
                        let (mut a, mut b) = ([z; 3], [z; 3]);
                        lin8(&mut a, &m[j / 4], |k| bc(p, k));
                        lin8(&mut b, &m[0], |k| bc(r, k));
                        if j & 3 < 3 {
                            lin8(&mut c[j & 3], &m[j / 4], |k| _mm512_and_si512(bc(p, k), bc(r, k)));
                        }
                        v[j & 3] = [F8([tr8(a[0]), tr8(a[1]), tr8(a[2])]), F8([tr8(b[0]), tr8(b[1]), tr8(b[2])])];
                        if j & 3 == 3 {
                            let u = &v;
                            let d = |x: usize, y: usize| [u[x][0].add(u[y][0]), u[x][1].add(u[y][1])];
                            for i in 0..3 {
                                t[i].fma(u[i][0], u[i][1]);
                            }
                            let (x, y) = (d(0, 1), d(2, 3));
                            t[3].fma(x[0], x[1]);
                            t[4].fma(y[0], y[1]);
                            t[7].fma(x[0].add(y[0]), x[1].add(y[1]));
                            let (x, y) = (d(0, 2), d(1, 3));
                            t[5].fma(x[0], x[1]);
                            t[6].fma(y[0], y[1]);
                        }
                    }
                    for i in 0..8 {
                        s[i].fma(
                            if i < 3 { t[i].red().add(F8([tr8(c[i][0]), tr8(c[i][1]), tr8(c[i][2])])) } else { t[i].red() },
                            e[q],
                        );
                    }
                }
                s
            },
        )
        .map(|s| s.iter().map(|w| w.sum()).collect())
        .reduce_with(fsum)
        .unwrap()
}
/// extension to the 64 outer points, as a convolution over the four high index bits in the basis where it has 81 terms
macro_rules! mob { ($a:ident, $o:literal) => { mob!(@ $a, $o, 1); mob!(@ $a, $o, 2); mob!(@ $a, $o, 4); mob!(@ $a, $o, 8); }; (@ $a:ident, $o:literal, $d:literal) => { mob!(# $a, $o, $d, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15); };
    (# $a:ident, $o:literal, $d:literal, $($i:literal)*) => { $( if $i & $d == $o * $d { $a[$i] = _mm512_xor_si512($a[$i], $a[$i ^ $d]); } )* } }
unsafe fn table81(t: &mut [V; 64], tb: &mut [V]) {
    for u in 0..4 {
        let mut a: [V; 16] = std::array::from_fn(|g| t[4 * g + u]);
        mob!(a, 0);
        for g in 0..16 {
            t[4 * g + u] = a[g];
        }
    }
    for g in 0..16 {
        let mut a = [_mm512_setzero_si512(); 16];
        (a[1], a[2], a[4], a[8]) = (t[4 * g], t[4 * g + 1], t[4 * g + 2], t[4 * g + 3]);
        mob!(a, 1);
        for v in 0..16 {
            tb[16 * v + g] = a[v];
        }
    }
}
unsafe fn extend81(nib: &[[u8; 16]], tb: &[V], out: &mut [V]) {
    assert!(tb.len() == 256);
    for (o, n) in out.chunks_exact_mut(16).zip(nib) {
        let mut a = [_mm512_setzero_si512(); 16];
        macro_rules! u { ($($s:literal)*) => { $( let p = tb.as_ptr().add(16 * (n[$s] & 15) as usize); u!(@ $s, p, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15); )* }; (@ $s:literal, $p:ident, $($u:literal)*) => { $( if $u & !$s == 0 { a[$s ^ $u] = _mm512_xor_si512(a[$s ^ $u], *$p.add($u)); } )* } }
        u!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
        mob!(a, 1);
        for i in 0..16 {
            o[i] = a[i];
        }
    }
}
/// values of the skip polynomial on the 64 points outside the domain, before scaling
fn skip8(ab: &[u64], e8: &[F8], zb: usize) -> Vec<F> {
    let sk = skip();
    let nib: [[u8; 16]; 32] =
        std::array::from_fn(|r| std::array::from_fn(|s| (0..16).filter(|u| u & !s == 0).fold(0, |a, u| a ^ sk.ix[r][u] & 15)));
    let av = ab
        .par_chunks(2 * RW * 8)
        .enumerate()
        .fold(
            || (vec![W8::zero(); 128], vec![unsafe { _mm512_setzero_si512() }; 768]),
            |(mut acc, mut ex), (gi, o)| unsafe {
                if 8 * gi + 7 >= zb {
                    for q in 0..3 {
                        let e = e8[3 * gi + q];
                        let (xa, r) = ex.split_at_mut(256);
                        let (xb, r) = r.split_at_mut(256);
                        let (ea, eb) = r.split_at_mut(128);
                        {
                            let (ta, tb) = ea.split_at_mut(64);
                            let (ta, tb): (&mut [V; 64], &mut [V; 64]) = (ta.try_into().unwrap(), tb.try_into().unwrap());
                            for (t, s) in [(&mut *ta, 0), (&mut *tb, RW)] {
                                for j in 0..64 {
                                    t[j] = _mm512_loadu_si512(o.as_ptr().add(8 * (s + 64 * q + j)) as *const _);
                                }
                                transpose64(t);
                            }
                            for i in 0..64 {
                                acc[64 + i].fmak(e, _mm512_and_si512(ta[i], tb[i]));
                            }
                            table81(ta, xa);
                            table81(tb, xb);
                        }
                        for y in 0..64 {
                            if y % 16 == 0 {
                                extend81(&nib[y / 2..], xa, ea);
                                extend81(&nib[y / 2..], xb, eb);
                            }
                            let (z, y, mut pl) = (y % 16 * 4 + y / 16, y % 16, [_mm512_setzero_si512(); 15]);
                            for i in 0..8 {
                                for j in 0..8 {
                                    pl[i + j] = _mm512_ternarylogic_epi64(pl[i + j], ea[16 * i + y], eb[16 * j + y], 0x78);
                                }
                            }
                            for k in (8..15).rev() {
                                for d in [4, 5, 7, 8] {
                                    pl[k - d] = _mm512_xor_si512(pl[k - d], pl[k]);
                                }
                            }
                            acc[z].fmak(e, _mm512_xor_si512(pl[0], crate::fast::dotk(&pl[1..8], &sk.gp[1..])));
                        }
                    }
                }
                (acc, ex)
            },
        )
        .map(|x| x.0.iter().map(|w| w.sum()).collect())
        .reduce_with(fsum)
        .unwrap();
    (0..64)
        .map(|z| {
            let mut s = Wide::zero();
            for i in 0..64 {
                s.acc(av[64 + i].widek(sk.lag[z ^ i]));
            }
            s.red() + av[z]
        })
        .collect()
}
fn wsum(mut a: Vec<Wide>, b: Vec<Wide>) -> Vec<Wide> {
    for (x, y) in a.iter_mut().zip(b) {
        x.acc(y);
    }
    a
}
fn fsum(mut a: Vec<F>, b: Vec<F>) -> Vec<F> {
    for (x, y) in a.iter_mut().zip(b) {
        *x += y;
    }
    a
}
pub fn fold1(v: &[F], x: F) -> Vec<F> {
    v.par_chunks(2).with_min_len(2048).map(|p| if p.len() == 2 { p[0] + x * (p[0] + p[1]) } else { p[0] + x * p[0] }).collect()
}
/// (sum a0 b0, sum da db) over pairs
pub fn sc_msg(a: &[F], b: &[F]) -> [F; 2] {
    if a.len() == 1 || b.len() == 1 {
        let d = |v: &[F]| v[0] + *v.get(1).unwrap_or(&F::ZERO);
        return [a[0] * b[0], d(a) * d(b)];
    }
    let r = a
        .par_chunks(4096)
        .zip(b.par_chunks(4096))
        .map(|(a, b)| {
            let (mut s, mut t) = (Wide::zero(), Wide::zero());
            for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
                s.acc(p[0].wide(&q[0]));
                t.acc((p[0] + p[1]).wide(&(q[0] + q[1])));
            }
            vec![s, t]
        })
        .reduce(|| vec![Wide::zero(); 2], wsum);
    [r[0].red(), r[1].red()]
}
pub type T3 = [F; 3];
#[inline(always)]
pub fn pair(p: &[T3]) -> (F, F) {
    let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] };
    (p[0][0] * p[0][1] + p[0][2], (p[0][0] + q[0]) * (p[0][1] + q[1]))
}
pub fn fold3(v: &[T3], x: F) -> Vec<T3> {
    v.par_chunks(2)
        .with_min_len(1024)
        .map(|p| {
            let q = if p.len() == 2 { p[1] } else { [F::ZERO; 3] };
            std::array::from_fn(|i| p[0][i] + x * (p[0][i] + q[i]))
        })
        .collect()
}
/// sum_blk wt[blk] * bit(blk, j, i), index i*256+j
fn bit_sum(w: &[u64], st: usize, wt: &[F], n: usize) -> Vec<F> {
    if GF {
        let s = (0..(n + 63) / 64)
            .into_par_iter()
            .fold(
                || vec![F8::zero(); 8 * st],
                |mut o, g| unsafe {
                    let m = mats8(&wt[64 * g..64 * g + 64]);
                    for j in (0..st).step_by(8) {
                        let mut t: [V; 64] =
                            std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _));
                        transpose64(&mut t);
                        for x in t.iter_mut() {
                            *x = tr8(*x);
                        }
                        let p = std::hint::black_box(t.as_ptr() as *const i64);
                        for i in 0..64 {
                            lin8(&mut o[8 * j + i].0, &m, |k| _mm512_set1_epi64(*p.add(8 * i + k)));
                        }
                    }
                    o
                },
            )
            .reduce_with(|a, b| a.iter().zip(b).map(|(x, y)| x.add(y)).collect())
            .unwrap();
        let mut o = vec![F::ZERO; 1 << 14];
        for (k, x) in s.iter().enumerate() {
            o[k % 64 * 256 + k / 64 * 8..][..8].copy_from_slice(&F8(x.0.map(|y| unsafe { tr8(y) })).un());
        }
        return o;
    }
    (0..(n + 63) / 64)
        .into_par_iter()
        .fold(
            || vec![F::ZERO; 1 << 14],
            |mut o, g| unsafe {
                let lm = LinMap::new(&wt[64 * g..64 * g + 64]);
                for j in (0..st).step_by(8) {
                    let mut t: [V; 64] =
                        std::array::from_fn(|u| _mm512_loadu_si512(w.as_ptr().add((64 * g + u) * st + j) as *const _));
                    transpose64(&mut t);
                    for i in 0..64 {
                        let x: [u64; 8] = std::mem::transmute(t[i]);
                        for l in 0..8 {
                            o[i * 256 + j + l] += lm.word(0, x[l]);
                        }
                    }
                }
                o
            },
        )
        .reduce_with(fsum)
        .unwrap()
}

pub fn prove(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool) -> Option<Vec<u64>> {
    checked(ci, key, wit, seed, log, Dbg::default())
}
/// All masks, salts and leaf keys are F(sd; tag); sd (8 words) must bind key, statement and witness (view).
pub fn prove_b2(ci: &Circuit, key: &Dg, wit: Witness, sd: &[u64], log: bool) -> Option<Vec<u64>> {
    let (sh, f) = (&ci.sh, |t, n| crate::blake2::stream(sd, t, n));
    assert!(sh.zk && sh.ns > 0 && sd.len() == 8);
    checked(
        ci,
        key,
        wit,
        &[0; 4],
        log,
        Dbg {
            tape: [sd, &f("lkey", 128)].concat(),
            rnd: Some((
                f("zone", sh.zb() * sh.stride()),
                f("mask", 3 << sh.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(),
            )),
            ..Default::default()
        },
    )
}
pub fn view<'a>(ci: &Circuit, w: &'a Witness) -> Vec<&'a [u8]> {
    w.w.chunks(ci.sh.stride())
        .take(w.used)
        .map(|b| &b[160..])
        .chain([&w.x[..]])
        .map(|b| unsafe { std::slice::from_raw_parts(b.as_ptr() as *const u8, 8 * b.len()) })
        .collect()
}
fn checked(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool, mut dbg: Dbg) -> Option<Vec<u64>> {
    // a proof of an invalid witness leaks the violated constraint: refuse it, and check a hiding proof before release
    if !wit.ok {
        return None;
    }
    let mut os = [0u8; 32];
    if ci.sh.zk {
        std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").ok()?, &mut os).ok()?;
    }
    let seed = &h3(
        tweak(T_PRG, 3, 0, ci.sh.sid()),
        seed,
        &std::array::from_fn(|i| u64::from_le_bytes(os[8 * i..8 * i + 8].try_into().unwrap())),
        &ci.vk,
    );
    let x = wit.x;
    let p = prove_dbg(ci, key, wit, seed, log, &mut dbg)?;
    if ci.sh.zk {
        let mut c = Cx::native();
        let (k, x) = (c.cd(key), std::array::from_fn(|i| c.ck(x[i + 1])));
        verify_in(&mut c, ci, k, &x, &p);
        if !c.ok {
            return None;
        }
    }
    Some(p)
}
/// Digest of the prover's source: two builds that could pick different nonces never share masks under a repeated seed.
pub fn src_id() -> &'static Dg {
    static S: OnceLock<Dg> = OnceLock::new();
    S.get_or_init(|| {
        khb(
            cls(1023),
            concat!(
                include_str!("blake2.rs"),
                include_str!("prove.rs"),
                include_str!("pcs.rs"),
                include_str!("hash.rs"),
                include_str!("verify.rs"),
                include_str!("circuit.rs"),
                include_str!("block.rs"),
                include_str!("../../../../../shared/blake3-proof/prover/src/field.rs"),
                include_str!("fast.rs"),
                include_str!("wide.rs"),
                include_str!("../c/wide.c")
            )
            .as_bytes(),
        )
        .map(|x| x ^ (GF as u64 | (crate::wide::have() as u64) << 1 | (cfg!(target_feature = "vpclmulqdq") as u64) << 2))
    })
}
pub static DECODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Prover without the release check, with test hooks; the caller checks its output.
pub fn prove_dbg(ci: &Circuit, key: &Dg, wit: Witness, seed: &Dg, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> {
    if ci.sh.wide() {
        return crate::wide::prove_wide(ci, key, wit, log, dbg);
    }
    rayon::scope(|_| narrow(ci, key, wit, seed, log, dbg))
}
fn narrow(ci: &Circuit, key: &Dg, mut wit: Witness, seed: &Dg, log: bool, dbg: &mut Dbg) -> Option<Vec<u64>> {
    let sh = &ci.sh;
    let (nb, ng, ln, k0, lo, zk, st, zb) = (sh.nb, sh.ng(), sh.lanes, sh.k0(), sh.lo(), sh.zk, sh.stride(), sh.zb());
    let mut t0 = Instant::now();
    let mut lap = |s: &str| {
        if log {
            eprint!("{} {:.1} | ", s, t0.elapsed().as_secs_f64() * 1e3);
        }
        t0 = Instant::now();
    };
    let sk = skip();
    let n8 = (wit.used + 7) / 8;
    let m0 = sh.m(0);
    assert!(!zk || sh.lv[0].t <= 64);
    // bind the coins to key, statement and witness, so that a repeated seed cannot reuse masks on different data
    let mut sd = h3(tweak(T_PRG, 2, 0, 0), seed, key, &[0x243f6a8885a308d3, 0, 0, 0]);
    if zk && dbg.tape.is_empty() {
        sd = h3(tweak(T_PRG, 2, 3, 0), &sd, src_id(), &[0; 4]);
        for (i, c) in sh.encode().chunks(8).enumerate() {
            sd = h(tweak(T_PRG, 2, 2, i as u64), &sd, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0)));
        }
        for (i, c) in wit.w.chunks(st).take(wit.used).flat_map(|b| b[160..].chunks(8)).enumerate() {
            sd = h(tweak(T_PRG, 2, 1, i as u64), &sd, c.try_into().unwrap());
        }
    }
    let seed = &sd;
    let mut ab: Vec<u64> = zeroed(n8 * 2 * RW * 8);
    assert!(zb % 8 == 0 && wit.w.len() >= 8 * n8 * st);
    wit.w.par_chunks_mut(8 * st).zip(ab.par_chunks_mut(2 * RW * 8)).enumerate().for_each(|(g, (w, o))| {
        if 8 * g >= zb {
            trace8(w, st, o)
        } else {
            o.fill(0)
        }
    });
    let mut g: Vec<F> = vec![];
    if zk {
        let r;
        (r, g) = dbg
            .rnd
            .clone()
            .unwrap_or_else(|| (prg(seed, 0, zb * st), prg(seed, 1, 3 << m0).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()));
        for e in g[sh.dim(0)..].iter_mut() {
            *e = F::ZERO;
        }
        for b in 0..zb {
            for j in 0..sh.words() {
                wit.w[b * st + j] = r[b * st + j];
            }
        }
    }
    let lv12 = wit.x[6] << 12;
    assert!(wit.x[6] < 1 << 16, "public word 6 is the rank");
    let fmt = |s: &Shape, l: usize| {
        let mut f = fmt(s, l);
        f.sid |= lv12;
        f.reg = *key;
        f
    };
    let f0 = fmt(sh, 0);
    let mut msg: Vec<u64> = zeroed(f0.w * sh.dim(0).next_multiple_of(64) + 8);
    msg[f0.w * sh.dim(0)..].fill(0);
    msg[..f0.w * sh.dim(0)].par_chunks_mut(f0.w).with_min_len(256).enumerate().for_each(|(p, o)| {
        let s = (p >> lo) * st + (p & ((1 << lo) - 1));
        for r in 0..sh.rows {
            o[r] = wit.w[s + (r << lo)];
        }
        if zk {
            o[sh.rows..].copy_from_slice(&g[p].0);
        }
    });
    let tape = &dbg.tape[..];
    let mut ha = if tape.is_empty() { prg(seed, 2, sh.nkey()) } else { tape[tape.len() - 128..][..sh.nkey()].to_vec() };
    ha.resize(f0.w + 8, 0);
    lap("trace");
    let cm = commit(&msg[..f0.w * sh.dim(0) + 8], f0, m0, sh.lv[0].d, sh.lv[0].t, &ha, seed, tape);
    lap("commit0");
    let mut c = Cx::native();
    let k0_ = c.cd(key);
    let mut ch =
        Ch { tr: Tr::new(&mut c, k0_, T_TR, sh.sid() | lv12, &Kv::default()), c, p: vec![], replay: &dbg.replay, att: dbg.att };
    ch.tr.fresh(&mut ch.c, &wit.x);
    ch.words(&[&cm.root[..], &ha[..sh.nkey()]].concat());
    macro_rules! mark {
        ($p:expr, $c:expr) => {
            let o = ch.p.len();
            dbg.pads.extend($p.iter().enumerate().map(|(i, &p)| (o + 3 * i, p, $c)));
        };
    }
    let mut pp = PadPos(P_STAR);
    let mut bw = vec![F::ZERO; 256];
    let pad = |p: usize| if zk { g[p] } else { F::ZERO };
    let mut nx = || if zk { pp.next() } else { 0 };
    let mut r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).collect();
    let mut p = ch.tr.chal().v;
    while r.len() < ng + 6 {
        r.push(p);
        p = p.sq();
    }
    let mut mu = vec![F::ONE, p];
    for l in 1..=ln {
        mu.push(mu[l] * p);
    }
    let mut eh = eq_table(&r[6..], F::ONE);
    // univariate skip
    let e8: Vec<F8> =
        (0..3 * n8).map(|g| F8::pack(&std::array::from_fn::<F, 8, _>(|l| eh[g % 3 + 4 * (g / 3 * 8 + l)]))[0]).collect();
    let kap = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    let rv: Vec<F> = skip8(&ab, &e8, zb).iter().map(|x| x.mulk(kap(0))).collect();
    let rc: Vec<F> = (0..63)
        .map(|k| {
            let mut s = Wide::zero();
            for z in 0..64 {
                s.acc(rv[z].widek(sk.inv[z][k]));
            }
            s.red()
        })
        .collect();
    mark!((P_SKIP..P_SKIP + 63).collect::<Vec<_>>(), F::ONE);
    let z = ch.send(&(0..63).map(|k| rc[k] + pad(P_SKIP + k)).collect::<Vec<_>>());
    let s6 = z + z.frob(2) + z.frob(4) + z.frob(6);
    if s6.is_zero() {
        return None;
    }
    let mut claim = F::ZERO;
    let mut p = s6;
    for k in 0..63 {
        claim += p * rc[k];
        bw[P_SKIP + k] = p;
        p = p * z;
    }
    lap("skip");
    let lz = lagrange(z);
    let lm = LinMap::new(&lz);
    // in the first six rounds each fold is fused with the next message
    let gmsg = |c: &[T3], b: usize, e: &F, s: &mut Vec<Wide>| {
        let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
        for (i, p) in c.chunks_exact(2).enumerate() {
            let (u, w) = pair(p);
            let k = 1u64 << (i << (b + 1));
            s0.acc(u.widek(k));
            s2.acc(w.widek(k));
        }
        s[0].acc(s0.red().wide(e));
        s[1].acc(s2.red().wide(e));
    };
    let mut v: Vec<T3> = zeroed(if GF { 0 } else { n8 * 8 * RW });
    let (mut v8, mut s2): (Vec<T8>, Vec<F>) = (vec![], vec![]);
    let mut nxt = if GF {
        s2 = first2(&mut ab, &lz, &e8);
        vec![(s2[0] + s2[2].mulk(4)).widek(1), (s2[3] + s2[4].mulk(4)).widek(1)]
    } else {
        v.par_chunks_mut(64)
            .with_min_len(24)
            .enumerate()
            .fold(
                || vec![Wide::zero(); 2],
                |mut s, (gi, c)| {
                    let o = (gi / 24) * 2 * RW * 8 + 512 * (gi % 3) + gi / 3 % 8;
                    for (j, e) in c.iter_mut().enumerate() {
                        let (a, b) = (ab[o + 8 * j], ab[o + 8 * (j + RW)]);
                        *e = [lm.word(0, a), lm.word(0, b), lm.word(0, a & b)];
                    }
                    gmsg(c, 0, &eh[gi % 3 + 4 * (gi / 3)], &mut s);
                    s
                },
            )
            .reduce_with(wsum)
            .unwrap()
    };
    if !GF {
        ab = vec![];
    }
    lap("fold");
    let dw: Vec<u64> = (0..8).map(dot_w).collect();
    let mut dl: Vec<T3> = wit.ab[ln]
        .par_chunks(8)
        .flat_map_iter(|g| {
            let s = g.iter().fold(F::ZERO, |s, x| s + x.0 * x.1).mulk(dw[0]);
            let dw = &dw;
            g.iter().enumerate().map(move |(i, x)| [x.0.mulk(dw[i]), x.1, if i == 0 { s } else { F::ZERO }])
        })
        .collect();
    let mut xz = vec![];
    let mut cols: Vec<Vec<T3>> = vec![];
    for b in 0..nb + 8 {
        let hh;
        if b < 6 {
            let g = if b < 3 {
                vec![Wide::zero(); 2]
            } else {
                dl.par_chunks(64 >> b)
                    .with_min_len(256)
                    .zip(&eh)
                    .fold(
                        || vec![Wide::zero(); 2],
                        |mut s, (c, e)| {
                            gmsg(c, b, e, &mut s);
                            s
                        },
                    )
                    .reduce(|| vec![Wide::zero(); 2], wsum)
            };
            hh = [0, 1].map(|i| (nxt[i].red() + mu[ln + 1] * g[i].red()).mulk(kap(b + 1)));
        } else {
            if b == 6 {
                cols.push(v.chunks(3).flat_map(|c| [c[0], c[1], c[2], [F::ZERO; 3]]).collect());
                for l in 0..=ln {
                    let mut u: Vec<T3> = if l == ln {
                        std::mem::take(&mut dl)
                    } else {
                        wit.ab[l].par_iter().map(|&(a, b)| [a, b, a * b]).collect()
                    };
                    if u.is_empty() {
                        u.push([F::ZERO; 3]);
                    }
                    cols.push(u);
                }
            }
            eh = eh.chunks(2).map(|p| p[0] + p[1]).collect();
            let mut h = [F::ZERO; 2];
            for (c, m) in cols.iter().zip(&mu) {
                let s = c
                    .par_chunks(2)
                    .with_min_len(1024)
                    .zip(&eh)
                    .fold(
                        || vec![Wide::zero(); 2],
                        |mut s, (p, e)| {
                            let (u, w) = pair(p);
                            s[0].acc(u.wide(e));
                            s[1].acc(w.wide(e));
                            s
                        },
                    )
                    .reduce(|| vec![Wide::zero(); 2], wsum);
                h[0] += *m * s[0].red();
                h[1] += *m * s[1].red();
            }
            hh = h;
        }
        if r[b].is_zero() {
            return None;
        }
        let h1 = (claim + hh[0]) * r[b].inv() + hh[1];
        let (p1, p2) = (nx(), nx());
        mark!([p1, p2], F::ONE);
        let x = ch.send(&[h1 + pad(p1), hh[1] + pad(p2)]);
        bw[p1] = r[b] + x;
        bw[p2] = r[b] + x * x;
        claim = hh[0] + x * (h1 + x * hh[1]);
        xz.push(x);
        if GF && b < 6 {
            if b == 0 {
                nxt = [[0, 1, 3], [5, 6, 7]]
                    .iter()
                    .map(|&[a, c, d]| (s2[a] + x * (s2[a] + s2[c] + s2[d] + x * s2[d])).widek(1))
                    .collect();
            } else if b == 1 {
                v8 = zeroed(16 * e8.len());
                nxt = from_bits(&ab, &lz, &xz, &e8, &mut v8);
                ab = vec![];
            } else {
                let x8 = F8::all(&x);
                nxt = v8
                    .par_chunks_mut(16)
                    .zip(&e8)
                    .with_min_len(8)
                    .fold(
                        || [W8::zero(); 2],
                        |mut s, (c, e)| {
                            for j in 0..32 >> b {
                                for i in 0..3 {
                                    c[j][i] = c[2 * j][i].add(c[2 * j][i].add(c[2 * j + 1][i]).mul(x8));
                                }
                            }
                            if b < 5 {
                                unsafe {
                                    gmsg8(&c[..32 >> b], b + 1, *e, &mut s);
                                }
                            }
                            s
                        },
                    )
                    .map(w2)
                    .reduce_with(wsum)
                    .unwrap();
            }
            if b == 5 {
                v = std::mem::take(&mut v8)
                    .chunks(48)
                    .flat_map(|c| {
                        let u = [0, 16, 32].map(|q| c[q].map(|y| y.un()));
                        (0..24).map(move |i| [0, 1, 2].map(|k| u[i % 3][k][i / 3]))
                    })
                    .collect();
            }
            if b >= 3 {
                dl = fold3(&dl, x);
            }
        } else if b < 6 {
            let mut u: Vec<T3> = zeroed(v.len() / 2);
            nxt = u
                .par_chunks_mut(32 >> b)
                .zip(v.par_chunks(64 >> b))
                .with_min_len(64)
                .enumerate()
                .fold(
                    || vec![Wide::zero(); 2],
                    |mut s, (gi, (o, c))| {
                        for (e, p) in o.iter_mut().zip(c.chunks_exact(2)) {
                            *e = std::array::from_fn(|i| p[0][i] + x * (p[0][i] + p[1][i]));
                        }
                        if b < 5 {
                            gmsg(o, b + 1, &eh[gi % 3 + 4 * (gi / 3)], &mut s);
                        }
                        s
                    },
                )
                .reduce_with(wsum)
                .unwrap();
            v = u;
            if b >= 3 {
                dl = fold3(&dl, x);
            }
        } else {
            for c in cols.iter_mut() {
                *c = fold3(c, x);
            }
        }
    }
    lap("zero");
    let mut ev: Vec<F> = cols.iter().flat_map(|c| [c[0][0], c[0][1]]).collect();
    let mut l1 = F::ZERO;
    let pm: Vec<usize> = (0..6 + 2 * ln).map(|_| nx()).collect();
    if zk {
        let (mut m1, mut m2) = (g[pm[0]], g[pm[1]]);
        for q in 0..ln + 2 {
            let (a, b) = (g[pm[2 + 2 * q]], g[pm[3 + 2 * q]]);
            m1 += mu[q] * (ev[2 * q] * b + ev[2 * q + 1] * a);
            m2 += mu[q] * a * b;
        }
        mark!(pm[..2], F::ONE);
        l1 = ch.send(&[m1, m2]);
        bw[pm[0]] = l1;
        bw[pm[1]] = l1 * l1;
        for i in 0..ev.len() {
            ev[i] += l1 * g[pm[2 + i]];
        }
    }
    mark!(pm[2..], l1);
    let al = ch.send(&ev);
    let mut ap = vec![F::ONE];
    for i in 0..5 + 3 * ln {
        ap.push(ap[i] * al);
    }
    for q in 0..ln + 2 {
        let (ca, cb) = if q == 0 { (1, 2) } else { (3 * q, 3 * q + 1) };
        bw[pm[2 + 2 * q]] = l1 * ap[ca];
        bw[pm[3 + 2 * q]] = l1 * ap[cb];
    }
    let coef = {
        let w = |v: &[F]| -> Vec<Fv> { v.iter().map(|x| ch.c.cf(*x)).collect() };
        let (a, m, x) = (w(&ap), w(&mu), w(&xz[3..6]));
        vals(&slot_coef(&mut ch.c, ln, &a, &m, &x))
    };
    macro_rules! padded {
        ($h:expr) => {{
            let h = $h;
            let (p0, p2) = (nx(), nx());
            mark!([p0, p2], F::ONE);
            let r = ch.send(&[h[0] + pad(p0), h[1] + pad(p2)]);
            if zk {
                for e in bw.iter_mut() {
                    *e = *e * r;
                }
                bw[p0] = F::ONE;
                bw[p2] = r + r * r;
            }
            r
        }};
    }
    // lincheck
    let mut eb = eq_table(&xz[8..], F::ONE);
    for b in 0..zb {
        eb[b] = F::ZERO;
    }
    let (mut zz, mut mm) =
        rayon::join(|| bit_sum(&wit.w, st, &eb, wit.used), || left_mul([ap[1], ap[2], F::ONE], &lz, &eq_table(&xz[..8], F::ONE)));
    let xb = &xz[8..];
    let (mut zlo, mut rl) = (vec![], vec![]);
    for b in 0..8 {
        if b == lo {
            zlo = zz.clone();
        }
        let r = padded!(sc_msg(&mm, &zz));
        mm = fold1(&mm, r);
        zz = fold1(&zz, r);
        rl.push(r);
    }
    let mut wst = F::ZERO;
    if zk {
        let (mb, em) = (64 >> lo, eq_table(&xb[..k0 - 3], F::ONE));
        let mut wt = vec![F::ZERO; 64];
        wt[mb..mb + em.len()].copy_from_slice(&em);
        let mut zm = bit_sum(&wit.w, st, &wt, 64);
        for b in 0..lo {
            zm = fold1(&zm, rl[b]);
        }
        let p = nx();
        mark!([p], F::ONE);
        let l2 = ch.send(&[dot(&rl[lo..].iter().fold(zm.clone(), |v, r| fold1(&v, *r)), &mm)
            + g[p]
            + F::k(msg[P_STAR * f0.w + star_row(sh)])]);
        wst = l2;
        bw[p] = wst;
        for (a, b) in zlo.iter_mut().zip(&zm) {
            *a += l2 * *b;
        }
        for (i, e) in em.iter().enumerate() {
            eb[mb + i] = l2 * *e;
        }
        let ej = eq_table(&rl[..8], F::ONE);
        let all: Vec<F> = em.iter().flat_map(|e| ej[..sh.words()].iter().map(move |j| *e * *j)).collect();
        if l1.is_zero() || wst.is_zero() || rank_f2(&all) < 192 {
            return None;
        }
        dbg.mw = all.iter().map(|e| *e * l2).collect();
    }
    dbg.s_off = ch.p.len();
    let er = eq_table(&rl[lo..8], F::ONE);
    let nr = 1 << k0;
    let s0 = ch.send(&zlo.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>());
    let s1 = Fv::pack(&ch.tr.more(&mut ch.c)).v;
    lap("lin");
    // row rounds on the Gram matrix
    let cw = sh.words() - J_IO;
    let mut ag = vec![F::ZERO; cw * sh.cap().next_multiple_of(8 << ci.kb)];
    let sc = rl.iter().fold(F::ONE, |s, x| s * *x);
    let eg = eq_table(&xz[6..], F::ONE);
    {
        let (rh, rl) = marg(&eg, ci.kb);
        let (kb, mut al) = (ci.kb, vec![F::ZERO; if ci.tb > 0 { cw * sh.cap() >> ci.kb } else { 0 }]);
        for s in 0..NS {
            left(ci, s, coef[s] * sc, &eg, &rh, |v, loc, u| {
                if loc {
                    al[cix(cw, v >> 8 >> kb << 8 | v & 255)] += u
                } else {
                    ag[cix(cw, v)] += u
                }
            });
        }
        ag.par_chunks_mut(cw << kb).zip(al.par_chunks(cw)).for_each(|(o, a)| {
            for (o, e) in o.chunks_mut(cw).zip(&rl) {
                for (x, y) in o.iter_mut().zip(a) {
                    *x += *y * *e;
                }
            }
        });
    }
    for (i, e) in eq_table(&xz[..3], sc * ap[5 + 3 * ln]).iter().enumerate() {
        ag[cix(cw, sh.one() + i as u32)] += *e;
    }
    if zk {
        ag[cix(cw, ((P_STAR >> lo) * 256 + (star_row(sh) << lo)) as u32)] += wst;
    }
    // glue part: per position, the row groups [ga, gb) on which the weights live, as (weight, witness) pairs
    let (mut ga, mut gb) = ((J_IO >> lo) & !1, sh.rows);
    let d0 = sh.dim(0);
    let ws = gb - ga + 1;
    let mut aw: Vec<[F8; 2]> = zeroed(d0.div_ceil(8) * ws); // 8 positions a vector
    let two = |c: &[[F8; 2]], i: usize, w: usize| {
        let p = c[i];
        (p, if i + 1 < w { [p[0].add(c[i + 1][0]), p[1].add(c[i + 1][1])] } else { p })
    };
    let ms = |c: &[[F8; 2]], w: usize, mut s: [W8; 2]| {
        for i in (0..w).step_by(2) {
            let (p, d) = two(c, i, w);
            s[0].fma(p[0], p[1]);
            s[1].fma(d[0], d[1]);
        }
        s
    };
    let mut s = aw
        .par_chunks_mut(ws)
        .with_min_len(32)
        .enumerate()
        .fold(
            || [W8::zero(); 2],
            |mut s, (g, c)| {
                for (q, o) in (ga..gb).zip(&mut *c) {
                    *o = [F8::zero(); 2];
                    let o: &mut [[u64; 8]; 6] = unsafe { std::mem::transmute(o) };
                    for l in 0..8 {
                        let p = 8 * g + l;
                        let j = (q << lo) + (p & ((1 << lo) - 1));
                        if j >= J_IO {
                            [o[0][l], o[1][l], o[2][l]] = ag[(p >> lo) * cw + j - J_IO].0;
                        }
                        o[3][l] = msg[p * f0.w + q];
                    }
                }
                for i in (0..ws - 1).step_by(2) {
                    let (p, d) = two(c, i, ws - 1);
                    s[0].fmak(p[0], p[1].0[0]);
                    s[1].fmak(d[0], d[1].0[0]);
                }
                s
            },
        )
        .map(w2)
        .reduce_with(wsum)
        .unwrap();
    drop(ag);
    let ee: Vec<Vec<F>> = (0..nr)
        .into_par_iter()
        .map(|q| {
            let (mut a, mut b) = (s0 * er[q], s1 * er[q]);
            (0..64)
                .map(|j| {
                    let o = if j < 32 { a } else { b };
                    a = a.sq();
                    b = b.sq();
                    o
                })
                .collect()
        })
        .collect();
    let z8 = F8::pack(&zlo);
    let r8 = sh.rows.div_ceil(8);
    let uu: Vec<F8> = (0..64 * r8)
        .into_par_iter()
        .with_min_len(16)
        .map(|x| {
            let (q, j) = (x / 64, x % 64);
            let mut s = W8::zero();
            for i in 0..64 {
                s.fmk(z8[i * nr / 8 + q], unsafe { _mm512_set1_epi64(moore()[j][i] as i64) });
            }
            (0..j).fold(s.red().mask(((1u32 << (sh.rows - 8 * q).min(8)) - 1) as u8), |a, _| a.sq())
        })
        .collect();
    let mut gm: Vec<F> = (0..nr * nr / 8)
        .into_par_iter()
        .with_min_len(16)
        .flat_map_iter(|i| {
            let (a, q) = (i / (nr / 8), i % (nr / 8));
            let mut s = W8::zero();
            if q < r8 {
                for (e, u) in ee[a].iter().zip(&uu[64 * q..]) {
                    s.fma(F8::all(e), *u);
                }
            }
            s.red().un()
        })
        .collect();
    let mut rr = vec![];
    for b in 0..k0 {
        let n = nr >> b;
        let mut h = [F::ZERO; 2];
        for p in (0..n).step_by(2) {
            h[0] += gm[p * n + p];
            h[1] += gm[p * n + p] + gm[p * n + p + 1] + gm[(p + 1) * n + p] + gm[(p + 1) * n + p + 1];
        }
        let w0 = gb - ga;
        let r = padded!([h[0] + s[0].red(), h[1] + s[1].red()]);
        rr.push(r);
        let (odd, e, x8) = (ga / 2 % 2, F8::pack(&eq_table(&rr, F::ONE)), F8::all(&r));
        (ga, gb) = (ga / 2 - odd, (gb + 1) / 2);
        s = aw
            .par_chunks_mut(ws)
            .with_min_len(64)
            .enumerate()
            .fold(
                || [W8::zero(); 2],
                |s, (g, c)| {
                    for i in (0..w0).step_by(2) {
                        let (p, d) = two(c, i, w0);
                        c[odd + i / 2] =
                            [p[0].add(d[0].mul(x8)), p[1].add(if b == 0 { x8.mulk(d[1].0[0]) } else { d[1].mul(x8) })];
                    }
                    if odd == 1 {
                        let mut o = [[0u64; 8]; 6];
                        for l in 0..8 {
                            let mut s = W8::zero();
                            for (x, k) in e.iter().zip(msg[(8 * g + l) * f0.w + (ga << (b + 1))..].chunks_exact(8)) {
                                s.fmak(*x, unsafe { _mm512_loadu_si512(k.as_ptr() as _) });
                            }
                            [o[3][l], o[4][l], o[5][l]] = s.sum().0;
                        }
                        c[0] = unsafe { std::mem::transmute(o) };
                    }
                    ms(c, gb - ga, s)
                },
            )
            .map(w2)
            .reduce_with(wsum)
            .unwrap();
        let u = fold1(&gm, r);
        let m = n / 2;
        gm = (0..m * m)
            .map(|i| {
                let (a, c) = (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]);
                a + r * (a + c)
            })
            .collect();
    }
    let comb = eq_table(&rr, F::ONE);
    let aw: Vec<[F; 2]> = aw
        .chunks(ws)
        .flat_map(|c| {
            let (a, b) = (c[0][0].un(), c[0][1].un());
            (0..8).map(move |l| [a[l], b[l]])
        })
        .take(d0)
        .collect();
    let mut f: Vec<F> = aw.iter().map(|x| x[1]).collect();
    f.resize(1 << m0, F::ZERO);
    let kj: Vec<F> = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect();
    let phi = LinMap::new(&sk.fb.iter().map(|e| dot(e, &kj)).collect::<Vec<_>>());
    let el = eq_table(&rl[..lo], F::ONE);
    let mut a: Vec<F> = (0..1usize << m0)
        .into_par_iter()
        .with_min_len(256)
        .map(|p| {
            let (b, l) = (p >> lo, p & ((1 << lo) - 1));
            let u = el[l] * eb[b];
            aw.get(p).map_or(F::ZERO, |x| x[0]) + phi.word(0, u.0[0]) + phi.word(1, u.0[1]) + phi.word(2, u.0[2])
        })
        .collect();
    if zk {
        let sp: Vec<F> = comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let l3 = ch.send(&[dot(&f, &bw), dot(&g, &a)]);
        if l3.is_zero() || a[P_STAR].is_zero() || rank_f2(&sp) < 192 {
            return None;
        }
        (dbg.comb, dbg.astar, dbg.inner, dbg.l3) = (comb.clone(), a[P_STAR], dot(&f, &a), l3);
        for p in 0..f.len() {
            f[p] += l3 * g[p];
            a[p] = a[p] * l3;
        }
        for p in 0..256 {
            a[p] += bw[p];
        }
    }
    let (xx, xd) = (wit.x, DECODE.load(std::sync::atomic::Ordering::Relaxed));
    let fx: Vec<u64> = if xd { f.iter().flat_map(|e| e.0).collect() } else { vec![] };
    drop(aw);
    drop(wit);
    if dbg.rnd.is_some() {
        dbg.f = f.clone();
    }
    lap("rows");
    let mut cols = vec![];
    let (xs, o0) = tail(
        &mut ch,
        sh,
        (lv12, key),
        f,
        a,
        cm,
        &mut |xs, cm| {
            cols = open_columns(cm, &msg, f0.w, m0, xs, sh.dim(0));
            cols.iter()
                .zip(xs)
                .map(|(col, &x)| {
                    let mut o = vec![0; f0.total()];
                    let s = if tape.is_empty() {
                        salts(seed, x)
                    } else {
                        crate::blake2::block(tape, "salt", 8 * sh.lv[0].t << sh.lv[0].d, x)
                    };
                    unsafe {
                        dress(f0, &ha, &s, col.as_ptr(), o.as_mut_ptr());
                    }
                    o
                })
                .collect()
        },
        &mut lap,
    )?;
    let p = ch.p;
    if xd {
        let mut c = Cx::native();
        let (k, x) = (c.cd(key), std::array::from_fn(|i| c.ck(xx[i + 1])));
        CAPTURE.set(true);
        verify_in(&mut c, ci, k, &x, &p);
        CAPTURE.set(false);
        assert!(c.ok);
        let n = sh.lv[0].t << sh.lv[0].d;
        let sl: Vec<u64> = if !zk {
            vec![]
        } else if tape.is_empty() {
            (0..n as u64).flat_map(|x| salts(seed, x)).collect()
        } else {
            crate::blake2::stream(tape, "salt", 8 * n)
        };
        let v = SEEN.lock().unwrap().take().unwrap();
        trial(sh, f0, &v, &msg, &fx, &sl, xx[5], &xx);
    }
    (dbg.xs, dbg.cols, dbg.open0) = (xs, cols, o0);
    if log {
        eprintln!();
    }
    Some(p)
}
/// (seeds, multiplier coefficients y_j a_j^i at j*w+i, g)
#[derive(Default)]
pub struct Pinned(Vec<u64>, Vec<u64>, pub Vec<u64>);
pub fn pin_msg(sh: &Shape, ch: &mut Ch, msg: &[u64]) -> Pinned {
    let (rho, w, mp) = (sh.pin.unwrap().rho, sh.pw(), lg(sh.k1()));
    let sd: Vec<u64> = ch.tr.squeeze(&mut ch.c, 2 * rho).iter().map(|x| x.v()).collect();
    let tb = |w: usize| {
        let mut z = vec![0; (w << lg(rho)) + 8];
        for (o, s) in z.chunks_mut(w).zip(sd.chunks(2)).take(rho) {
            o[0] = s[0];
            for i in 1..w {
                o[i] = kmul(o[i - 1], s[1]);
            }
        }
        z
    };
    let z = tb(w);
    let (ez, ef) = rayon::join(|| evals(&z, w, mp), || evals(msg, w, mp));
    let mut g: Vec<u64> = ez
        .chunks(w)
        .zip(ef.chunks(w))
        .map(|(a, b)| unsafe { kred(a.iter().zip(b).fold(_mm_setzero_si128(), |s, (x, y)| _mm_xor_si128(s, kwide(*x, *y)))) })
        .collect();
    intt(&mut g, 0);
    g.truncate(sh.k1());
    let z = tb(1 << lg(w));
    Pinned(sd, z, g)
}
/// Opening phase; open0 gives the hashed strings of the level-0 leaves.
pub fn tail(
    ch: &mut Ch,
    sh: &Shape,
    (lv12, key): (u64, &Dg),
    mut f: Vec<F>,
    mut a: Vec<F>,
    mut cm: Commit,
    open0: &mut dyn FnMut(&[u64], &Commit) -> Vec<Vec<u64>>,
    lap: &mut dyn FnMut(&str),
) -> Option<(Vec<u64>, (usize, usize))> {
    let mut pin = Pinned::default();
    fn rounds(ch: &mut Ch, a: &mut Vec<F>, f: &mut Vec<F>, n: usize) -> Option<Vec<F>> {
        (0..n)
            .map(|_| {
                let r = ch.send(&sc_msg(a, f));
                *a = fold1(a, r);
                *f = fold1(f, r);
                (!r.is_zero() && r != F::ONE).then_some(r)
            })
            .collect()
    }
    let nl = sh.lv.len();
    let fmt = |s: &Shape, l: usize| {
        let mut f = fmt(s, l);
        f.sid |= lv12;
        f.reg = *key;
        f
    };
    let (mut msg, seed, mut o0) = (vec![], &[0; 4], (vec![], (0, 0)));
    for l in 0..nl {
        let lv = sh.lv[l];
        let m = sh.m(l);
        let fw: Vec<u64> = f.iter().flat_map(|x| x.0).take(3 * sh.dim(l)).chain([0; 12296]).collect();
        let mut next = None;
        let (pn, o) = (sh.pinned(l), sh.pinned(l + 1).is_none() as usize);
        let (mut tz, mut sm, mut t8) = (vec![], (vec![], vec![]), vec![]);
        let w = if l + 1 < nl {
            let n = sh.lv[l + 1];
            let c = commit(&fw[..3 * sh.dim(l) + 8], fmt(sh, l + 1), sh.m(l + 1), n.d, n.t, &[], seed, &[]);
            ch.words(&c.root);
            next = Some(c);
            // rows of 2^k entries, 8 rows per vector; rank-one weights are summed over the rows first
            let (mut s, nf) = (ch.tr.chal().v, sh.dim(l + 1));
            let mut tn = |n: usize| {
                let mut t = vec![F::ONE; 1 << n];
                for b in 0..n {
                    for i in 0..1 << b {
                        t[i + (1 << b)] = t[i] * s;
                    }
                    s = s * s + s;
                }
                t
            };
            t8 = (0..nf.div_ceil(8) << n.k)
                .into_par_iter()
                .with_min_len(256)
                .map(|i| [rows8(&a, n.k, i, nf), rows8(&f, n.k, i, nf)])
                .collect();
            if o == 0 {
                pin = pin_msg(sh, ch, &fw);
                pin.2.clone()
            } else {
                sm.0 = tn(n.k);
                tz = tn(m - n.k);
                let z8 = F8::pack(&tz);
                sm.1 = t8
                    .par_chunks(1 << n.k)
                    .zip(&z8)
                    .with_min_len(64)
                    .fold(
                        || vec![W8::zero(); 1 << n.k],
                        |mut w, (c, z)| {
                            for (w, c) in w.iter_mut().zip(c) {
                                w.fma(c[1], *z);
                            }
                            w
                        },
                    )
                    .map(|w| w.iter().map(|x| x.sum()).collect())
                    .reduce_with(fsum)
                    .unwrap();
                dot(&sm.0, &sm.1).0.to_vec()
            }
        } else if let Some(p) = pn {
            f.resize(1 << m, F::ZERO);
            let io: Vec<F> = rounds(ch, &mut a, &mut f, p.mm)?.iter().map(|r| (F::ONE + *r).inv()).collect();
            let ze = ch.send(&f[..sh.nfin >> p.mm]);
            if ze.0[2] == 0 {
                return None;
            }
            let cz = coords(ze);
            let mut g: Vec<u64> = evals(&fw, 3, sh.mp())
                .chunks(3)
                .enumerate()
                .map(|(x, v)| {
                    let e = coord(
                        &cz,
                        io.iter().enumerate().fold(F([v[0], v[1], v[2]]), |s, (b, i)| s * (*i + F::k(omega_fast(x as u64 >> b)))),
                    );
                    let y = omega_fast(x as u64 >> p.mm);
                    e[0] ^ kmul(y, e[1] ^ kmul(y, e[2]))
                })
                .collect();
            intt(&mut g, 0);
            g.truncate(sh.k2());
            g
        } else {
            fw[..3 * sh.nfin].to_vec()
        };
        lap("commit");
        let nonce = ch.tr.grind_from(&w, lv.g, ch.att << 40)?;
        ch.words(&[&w[..], &[nonce]].concat());
        lap("grind");
        let (bits, gam) = query_bits(&mut ch.c, &mut ch.tr, &lv);
        let ff = fmt(sh, l);
        let xs: Vec<u64> =
            (0..lv.t).map(|j| (0..lv.d).fold((j as u64) << lv.d, |s, i| s | bits[j * lv.d + i].v() << i)).collect();
        let (p0, cs) = (ch.p.len(), if l == 0 { open0(&xs, &cm) } else { open_columns(&cm, &msg, ff.w, m, &xs, sh.dim(l)) });
        for (j, col) in cs.iter().enumerate() {
            ch.p.extend(col);
            cm.path(j, xs[j] as usize & ((1 << lv.d) - 1), &mut ch.p);
        }
        if l == 0 {
            o0 = (xs.clone(), (p0, ch.p.len()));
        }
        let mut gp = vec![gam.v];
        for i in 0..lv.t {
            gp.push(gp[i] * gam.v);
        }
        if let Some(p) = pn {
            let (pw, mp) = (sh.pw(), sh.mp());
            let (lw, na) = (lg(pw), mp - p.mm);
            let tn: Vec<Vec<u64>> = xs.iter().map(|&x| tensor(x, lg(p.rho))).collect();
            let zc = columns(&[&pin.1[..], &[0; 8200]].concat(), 1 << lw, &tn.iter().map(|t| &t[..]).collect::<Vec<_>>(), p.rho);
            let (mut u, mut z): (Vec<F>, Vec<F>) = (0..lv.t << lw)
                .map(|i| {
                    let (s, i) = (i >> lw, i & ((1 << lw) - 1));
                    (gp[s].mulk(if i < pw { cs[s][i] } else { 0 }), F::k(zc[s][i]))
                })
                .unzip();
            let ri = rounds(ch, &mut u, &mut z, lw)?;
            let sc = ri.iter().fold(F::ONE, |s, x| s * *x);
            let (t1, t2) = (weights(&xs, &gp[..lv.t], mp, lv.d), weights(&xs, &u, mp, lv.d));
            let cj: Vec<F> = pin
                .0
                .chunks(2)
                .take(p.rho)
                .map(|s| {
                    let mut a = s[1];
                    ri.iter().fold(F::k(s[0]), |v, r| {
                        let e = F::ONE + *r + r.mulk(a);
                        a = kmul(a, a);
                        v * e
                    })
                })
                .collect();
            a.resize(1 << na, F::ZERO);
            f.resize(1 << na, F::ZERO);
            for e in f.iter_mut() {
                *e = *e * sc;
            }
            let at = |i: usize| (i >> na) + ((i & ((1 << na) - 1)) << p.mm);
            for i in (0..1 << mp).map(at) {
                a.push(t1[i]);
                f.push(sc * F([*pin.2.get(i).unwrap_or(&0), *w.get(i).unwrap_or(&0), 0]));
            }
            for i in (0..1 << mp).map(at) {
                a.push(t2[i]);
                f.push(*cj.get(i).unwrap_or(&F::ZERO));
            }
            rounds(ch, &mut a, &mut f, na)?;
        } else if let Some(c) = &next {
            let (n, nf) = (sh.lv[l + 1], sh.dim(l + 1));
            let k = n.k;
            let x1: Vec<u64> = xs.iter().map(|x| x >> k).collect();
            for e in &mut sm.0 {
                *e = *e * gp[0];
            }
            let cs = if x1[lv.t - 1] < (n.t << n.d) as u64 {
                open_columns(c, &fw, 3 << k, m - k, &x1, nf)
            } else {
                columns(
                    &fw,
                    3 << k,
                    &x1.iter().map(|&x| tensor(x, m - k)).collect::<Vec<_>>().iter().map(|t| &t[..]).collect::<Vec<_>>(),
                    nf,
                )
            };
            for ((x, c), g) in xs.iter().zip(cs).zip(&gp[o..]) {
                sm.0.extend(tensor(*x, k).iter().map(|t| g.mulk(*t)));
                sm.1.extend(c.chunks(3).map(|e| F([e[0], e[1], e[2]])));
            }
            let mut rs = vec![];
            for b in 0..k {
                let h = t8
                    .par_chunks(2 << b)
                    .with_min_len(256)
                    .fold(
                        || [W8::zero(); 2],
                        |mut w, p| {
                            let (p, q) = (p[0], p[1 << b]);
                            w[0].fma(p[0], p[1]);
                            w[1].fma(p[0].add(q[0]), p[1].add(q[1]));
                            w
                        },
                    )
                    .map(|w| vec![w[0].sum(), w[1].sum()])
                    .reduce_with(fsum)
                    .unwrap();
                let r = ch.send(&fsum(h, sc_msg(&sm.0, &sm.1).to_vec()));
                if r.is_zero() || r == F::ONE {
                    return None;
                }
                rs.push(r);
                sm = (fold1(&sm.0, r), fold1(&sm.1, r));
                let r = F8::all(&r);
                t8.par_chunks_mut(2 << b).with_min_len(256).for_each(|p| {
                    let q = p[1 << b];
                    for i in 0..2 {
                        p[0][i] = p[0][i].add(p[0][i].add(q[i]).mul(r));
                    }
                });
            }
            let (e, rest) = (eq_table(&rs, F::ONE), &a[nf << k..]);
            let nt = rest.len() >> k;
            f = t8.chunks(1 << k).flat_map(|c| c[0][1].un()).take(nf).collect();
            a = t8
                .chunks(1 << k)
                .flat_map(|c| c[0][0].un())
                .take(nf)
                .chain(
                    (0..nt.div_ceil(8))
                        .flat_map(|g| {
                            let mut w = W8::zero();
                            for (i, e) in e.iter().enumerate() {
                                w.fma(rows8(rest, k, g << k | i, nt), F8::all(e));
                            }
                            w.red().un()
                        })
                        .take(nt),
                )
                .collect();
            if lv.d >= k {
                for (e, u) in a.iter_mut().zip(weights(&x1, &sm.0[o..], m - k, lv.d - k)) {
                    *e += u;
                }
            } else {
                for (x, g) in x1.iter().zip(&sm.0[o..]) {
                    for (e, t) in a.iter_mut().zip(tensor(*x, m - k)) {
                        *e += g.mulk(t);
                    }
                }
            }
            for (e, t) in a.iter_mut().zip(&tz) {
                *e += sm.0[0] * *t;
            }
        } else {
            f.resize(1 << m, F::ZERO);
            for (e, u) in a.iter_mut().zip(weights(&xs, &gp, m, lv.d)) {
                *e += u;
            }
            for _ in 0..m {
                let r = ch.send(&sc_msg(&a, &f));
                if r.is_zero() {
                    return None;
                }
                a = fold1(&a, r);
                f = fold1(&f, r);
            }
        }
        if let Some(c) = next {
            cm = c;
            msg = fw;
        }
        lap("open");
    }
    Some(o0)
}
/// entry i mod 2^k of the rows 8 (i >> k).. of v (n rows of 2^k)
#[inline(always)]
fn rows8(v: &[F], k: usize, i: usize, n: usize) -> F8 {
    let g = i >> k << 3;
    assert!(v.len() >= n << k);
    unsafe {
        F8::gather(
            v.as_ptr().add((g << k) + (i & ((1 << k) - 1))) as _,
            _mm512_sllv_epi64(_mm512_setr_epi64(0, 3, 6, 9, 12, 15, 18, 21), _mm512_set1_epi64(k as i64)),
            ((1u32 << (n - g).min(8)) - 1) as u8,
        )
    }
}
