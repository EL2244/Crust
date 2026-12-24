//! The Merkle tree over the encoded rows, its openings, and grinding.
use crate::cx::*;
use crate::field::*;
use crate::hash::*;
use crate::verify::*;
use rayon::prelude::*;
use std::arch::x86_64::*;
pub type D8 = [u32; 8];
unsafe fn put16(o: &[V; 16], d: *mut D8, n: usize) {
    let ix = _mm512_setr_epi32(0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120);
    for i in 0..8 {
        _mm512_mask_i32scatter_epi32((d as *mut i32).add(i) as _, ((1u32 << n) - 1) as u16, ix, o[i], 4);
    }
}
unsafe fn salts(seed: &Dg, j: usize, ub: usize) -> [[u64; 10]; 256] {
    let k = bcast(seed);
    let z = [_mm512_setzero_si512(); 16];
    let mut o = [[0u64; 10]; 256];
    for c in 0..18 {
        let (a, b) = tw16((9u64 << 60) | (j as u64) << 32 | (ub * 512 + c * 16) as u64);
        let r: [u64; 128] = std::mem::transmute(compress16(&k, &z, a, b));
        if c < 16 {
            for i in 0..16 {
                o[16 * c + i][..8].copy_from_slice(&r[8 * i..8 * i + 8]);
            }
        } else {
            for i in 0..128 {
                o[(c - 16) * 128 + i][8] = r[i];
            }
        }
    }
    o
}
#[inline(always)]
unsafe fn dress(tm: &[[u64; 10]], s: &[u64; 10], d: *const u64, u0: u64, nk: usize, o: *mut u64) {
    std::ptr::copy_nonoverlapping(s.as_ptr(), o, 9);
    let v: [__m128i; 5] = std::array::from_fn(|i| _mm_loadu_si128(s.as_ptr().add(2 * i) as _));
    let r = |q: usize| {
        let p = tm.as_ptr().add(q) as *const __m128i;
        let mut u = _mm_clmulepi64_si128(_mm_loadu_si128(p.add(4)), v[4], 0);
        for k in 0..4 {
            let x = _mm_loadu_si128(p.add(k));
            u = _mm_ternarylogic_epi64(u, _mm_clmulepi64_si128(x, v[k], 0), _mm_clmulepi64_si128(x, v[k], 0x11), 0x96);
        }
        u
    };
    let mut q = 0;
    while q + 2 < nk {
        _mm_storeu_si128(o.add(9 + q) as _, _mm_xor_si128(kred2(r(q), r(q + 1)), _mm_loadu_si128(d.add(q) as _)));
        q += 2;
    }
    if q + 1 < nk {
        *o.add(9 + q) = *d.add(q) ^ kred(r(q));
    }
    *o.add(8 + nk) = u0 ^ kred(r(nk - 1));
}
pub struct Tree {
    pub lv: Vec<Vec<Vec<D8>>>,
}
fn ublk(s: &Shape, mut v: usize) -> Option<usize> {
    let (mut u, mut p) = (0, 1);
    for g in &s.up {
        let (b, l, n) = grp(*g);
        let x = v & ((1 << b) - 1);
        if x >= n {
            return None;
        }
        u += p * x;
        p *= 3usize.pow(l as u32);
        v >>= b;
    }
    Some(u)
}
/// msg: k positions of nk-1 words, monomial basis
pub fn commit(s: &Shape, msg: &[u64], u0: &[u64], tm: &[[u64; 10]], seed: &Dg) -> Tree {
    let (nk, k) = (s.nk(), s.k());
    let ns = nk - 1;
    let m = (lg(k) as usize).max(8);
    let qb = s.qbits();
    assert!(m <= qb && u0.len() <= 2 << m);
    let mut a = msg.to_vec();
    a.resize(ns << m, 0);
    to_novel(&mut a, ns, m);
    let mut u = u0.to_vec();
    u.resize(2 << m, 0);
    to_novel(&mut u, 1, m + 1);
    let dp = s.depth();
    let n = 3usize.pow(dp as u32);
    let mut pk = vec![0u32; n + 16];
    for i in 1..n {
        pk[i] = pk[i / 3] << 2 | (i % 3) as u32;
    }
    let mut l0: Vec<Vec<D8>> = (0..s.t).map(|_| vec![[0; 8]; n]).collect();
    let pt: Vec<usize> = l0.iter_mut().map(|v| v.as_mut_ptr() as usize).collect();
    let tot = 9 + nk;
    let gam = &tb().gam;
    (0..s.t << (qb - m)).into_par_iter().for_each_init(
        || (vec![0u64; (ns << m) + 8], vec![0u64; 1 << m], vec![0u64; 16 * tot + 32]),
        |(buf, ub0, tmp), c| unsafe {
            let x0 = c << m;
            let j = x0 >> qb;
            let bl: Vec<_> =
                (0..1 << (m - 8)).filter_map(|i| ublk(s, ((x0 & ((1 << qb) - 1)) >> 8) + i).map(|u| (i, u))).collect();
            if bl.is_empty() {
                return;
            }
            ntt(buf.as_mut_ptr(), a.as_ptr(), ns, m, x0 as u64, k);
            let t = enc(c as u64);
            for i in 0..1 << m {
                ub0[i] = u[i] ^ kmul(t, u[i + (1 << m)]);
            }
            ntt(ub0.as_mut_ptr(), ub0.as_ptr(), 1, m, x0 as u64, 1 << m);
            for (i, ub) in bl {
                let sl = salts(seed, j, ub);
                for p in (0..243).step_by(16) {
                    let c = 16.min(243 - p);
                    for l in 0..c {
                        let r = 256 * i + gam[p + l] as usize;
                        dress(tm, &sl[p + l], buf.as_ptr().add(r * ns), ub0[r], nk, tmp.as_mut_ptr().add(l * tot));
                    }
                    let ld = |o: usize| {
                        let n = tot - o;
                        let mk = if n >= 8 { 0xff } else { (1u8 << n) - 1 };
                        let mut m: [V; 16] =
                            std::array::from_fn(|l| _mm512_maskz_loadu_epi64(mk, tmp.as_ptr().add(l * tot + o) as _));
                        transpose16(&mut m);
                        m
                    };
                    let tl = _mm512_loadu_si512(pk.as_ptr().add(243 * ub + p) as _);
                    let mut st = ld(0);
                    for (q, o) in (4..tot).step_by(8).enumerate() {
                        st = compress16(
                            &std::array::from_fn(|i| st[i]),
                            &ld(o),
                            tl,
                            _mm512_set1_epi32(tw(2, q, j) as i32),
                        );
                    }
                    put16(&st, (pt[j] as *mut D8).add(243 * ub + p), c);
                }
            }
        },
    );
    Tree {
        lv: l0
            .into_par_iter()
            .enumerate()
            .map(|(j, l)| unsafe {
                let mut lv = vec![l];
                let ix = _mm512_mullo_epi32(tw16(0).0, _mm512_set1_epi32(24));
                for d in 0..dp {
                    let c = &lv[d];
                    let n = c.len() / 3;
                    let mut o = vec![[0; 8]; n];
                    for p in (0..n).step_by(16) {
                        let e = 16.min(n - p);
                        let g = |i: usize| {
                            _mm512_mask_i32gather_epi32(
                                ix,
                                ((1u32 << e) - 1) as u16,
                                ix,
                                (c.as_ptr().add(3 * p) as *const i32).add(i) as _,
                                4,
                            )
                        };
                        put16(
                            &compress16(
                                &std::array::from_fn(g),
                                &std::array::from_fn(|i| g(8 + i)),
                                _mm512_loadu_si512(pk.as_ptr().add(p) as _),
                                _mm512_set1_epi32(tw(3, d, j) as i32),
                            ),
                            o.as_mut_ptr().add(p),
                            e,
                        );
                    }
                    lv.push(o);
                }
                lv
            })
            .collect(),
    }
}
pub fn column(s: &Shape, msg: &[u64], u0: &[u64], x: u64) -> Vec<u64> {
    let ns = s.nk() - 1;
    let mut a = vec![F::O; ns];
    let mut p = 1;
    for r in msg.chunks(ns) {
        for (o, v) in a.iter_mut().zip(r) {
            *o += F(kwide(*v, p));
        }
        p = kmul(p, x);
    }
    a.iter().map(|x| kred(x.0)).chain([u0.iter().rev().fold(0, |m, a| kmul(m, x) ^ a)]).collect()
}
impl Tree {
    pub fn open(&self, s: &Shape, col: &[u64], tm: &[[u64; 10]], seed: &Dg, j: usize, dg: &[usize], o: &mut Vec<u32>) {
        let mut p = dg.iter().rev().fold(0, |m, d| 3 * m + d);
        let nk = s.nk();
        let mut t = vec![0u64; 9 + nk];
        unsafe {
            dress(tm, &salts(seed, j, p / 243)[p % 243], col.as_ptr(), col[nk - 1], nk, t.as_mut_ptr());
        }
        for x in t {
            o.extend([x as u32, (x >> 32) as u32]);
        }
        for l in 0..dg.len() {
            for a in 0..3 {
                if a != p % 3 {
                    o.extend(self.lv[j][l][p / 3 * 3 + a]);
                }
            }
            p /= 3;
        }
    }
}
/// least nonce (counter low word) with g top zero bits in output word 7 and pred
pub fn grind(w: &[u32; 26], g: u32, pred: &(dyn Fn(&[u32]) -> bool + Sync)) -> u32 {
    let nt = if g > 6 { rayon::current_num_threads() as u32 } else { 1 };
    let ch = 1u32 << 12;
    let f = |s: u32| unsafe {
        let b = |i: usize| _mm512_set1_epi32(w[i] as i32);
        let (k, m) = (std::array::from_fn(b), std::array::from_fn(|i| b(8 + i)));
        let mk = _mm512_set1_epi32(if g == 0 { 0 } else { (!0u32 << (32 - g)) as i32 });
        for n in (s..s + ch).step_by(16) {
            let o = compress16(&k, &m, tw16(n as u64).0, b(25));
            let mut z = _mm512_testn_epi32_mask(o[7], mk);
            while z != 0 {
                let l = z.trailing_zeros();
                let r: [[u32; 16]; 16] = std::mem::transmute(o);
                if pred(&r.map(|x| x[l as usize])) {
                    return Some(n + l);
                }
                z &= z - 1;
            }
        }
        None
    };
    for r in 0.. {
        let x = if nt == 1 { f(r * ch) } else { (0..nt).into_par_iter().filter_map(|i| f((r * nt + i) * ch)).min() };
        if let Some(n) = x {
            return n;
        }
    }
    0
}
