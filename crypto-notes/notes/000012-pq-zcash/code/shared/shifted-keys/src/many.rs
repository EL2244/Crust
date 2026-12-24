//! The many-message key (scheme 4): the signer of notes/keys/rerandomisable-lattice-signatures.md, with its encoding.
use crate::{
    keccak::*,
    ring::*,
    signer::{Refusal, B64},
    words::*,
};
use std::array::from_fn;
#[allow(dead_code)]
mod t {
    include!(concat!(env!("OUT_DIR"), "/tables.rs"));
}
use t::{B2S, C2C, CEC, CS, DH, DK, EC, EH, F0, FH, FZ, KE, KM, M0, MX, WT, WZ};
pub type V6 = [Poly; 6];
pub type V10 = [Poly; 10];
pub const KEY: usize = 2688;
pub const CODE: usize = 1464;
pub const SIG: usize = 3840 + CODE;
pub const ROW: usize = KEY + SIG;
pub const EXPORT: usize = 4480;
pub const CAP: i64 = t::LC;
pub const GAM: i32 = t::GAM as i32;

pub struct Params {
    pub chain: Chain,
    pub rho: Word,
    pub pid: Word,
    pub a: Box<[[Poly; 11]; 6]>,
    pub b0: V6,
}
impl Params {
    pub fn new(chain: Chain) -> Params {
        use t::*;
        let rho = shake256(&[b"shifted-keys/matrix 6x11"]).take();
        let mut b: Vec<u8> = [Q, KK, LL, NR, DEL, DHH, WW, GAM, WT, WZ, KB, KC, T1C, R1L, R1H, R2L, R2H, LC, DK, DH, KE, SH, B2S, C2C, CEC, 512, CODE as i64]
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect();
        for v in [&EC[..], &MX, &M0, &KM, &FZ, &F0, &FH] {
            b.extend(v.iter().flat_map(|x| x.to_le_bytes()))
        }
        b.extend(CS.iter().flat_map(|x| x.to_le_bytes()));
        let pid = f("pid", &[&[4], &rho, &f("tables", &[&b]).take::<32>(), &chain.net.to_le_bytes(), &chain.id]).take();
        let a = expand_a::<6, 11>(&rho);
        Params { chain, rho, pid, b0: from_fn(|k| intt(&a[k][10])), a }
    }
    /// A x + y, in [0, q).
    pub fn f(&self, x: &[Poly], y: &[Poly]) -> V6 {
        let x: V10 = from_fn(|j| ntt(&x[j]));
        from_fn(|k| {
            let v = dot(&self.a[k][..10], &x);
            from_fn(|i| md(v[i] + y[k][i]))
        })
    }
    pub fn kd(&self, n: u8, t1: &V6) -> Word {
        planes6(t1, 14).chunks(128).enumerate().fold(self.pid, |s, (i, b)| shake128(&[&s, b, &[16, n, i as u8, 0, 0, 0, 0]]).take())
    }
    pub fn mu(&self, kd: &Word, m: &Word, n: u8) -> B64 {
        shake256(&[kd, &self.pid, m, &(n as u64 + (3 << 16)).to_le_bytes()]).take()
    }
    /// The transforms of -rk = b0 - 512 t1.
    fn neg_rk(&self, t1: &V6) -> V6 {
        from_fn(|k| ntt(&from_fn(|i| cen(self.b0[k][i] - 512 * t1[k][i]))))
    }
    /// A z1 - z0 rk, in [0, q).
    fn phi(&self, nrk: &V6, z0: &Poly, z1: &[Poly]) -> V6 {
        let x: [Poly; 11] = from_fn(|j| ntt(if j < 10 { &z1[j] } else { z0 }));
        from_fn(|k| {
            let mut a = self.a[k];
            a[10] = nrk[k];
            dot(&a, &x).map(md)
        })
    }
}
pub fn planes6(x: &V6, bits: usize) -> Vec<u8> {
    let mut o = vec![0u8; 256 * (6 * bits).div_ceil(8)];
    for p in 0..6 * bits {
        for i in 0..256 {
            o[256 * (p / 8) + i] |= ((x[p % 6][i] >> (p / 6) & 1) << (p % 8)) as u8
        }
    }
    o
}
pub fn key_bytes(t1: &V6) -> Vec<u8> {
    let p = planes6(t1, 14);
    p[..2560].iter().copied().chain(p[2560..].chunks(2).map(|c| c[0] | c[1] << 4)).collect()
}
pub fn parse_key(b: &[u8]) -> V6 {
    let mut x = [ZP; 6];
    for p in 0..84 {
        for i in 0..256 {
            let v = if p < 80 { b[256 * (p / 8) + i] } else { b[2560 + i / 2] >> (4 * (i % 2)) };
            x[p % 6][i] |= (v as i32 >> (p % 8) & 1) << (p / 6)
        }
    }
    x
}
fn sq(x: &[Poly]) -> i64 {
    x.iter().flatten().map(|&v| v as i64 * v as i64).sum()
}
fn hi(u: i32) -> i32 {
    (u + GAM / 2) / GAM % 256
}

pub struct Secret {
    pub s: [Poly; 16],
    pub k0: B64,
    pub kappa0: B64,
}
#[derive(Clone, PartialEq)]
pub struct Export {
    pub t: V6,
    pub kappa0: B64,
}
impl Secret {
    pub fn new(p: &Params, seed: &Word) -> Secret {
        let mut x = f("key", &[seed, &p.pid]);
        let r = x.take::<64>();
        Secret { s: from_fn(|j| expand_s(&r, j)), k0: x.take(), kappa0: x.take() }
    }
    pub fn export(&self, p: &Params) -> Export {
        Export { t: zip(&p.f(&self.s, &self.s[10..]), &p.b0, |a, b| md(a + b)), kappa0: self.kappa0 }
    }
}
impl Export {
    pub fn bytes(&self) -> Vec<u8> {
        [&pack(&self.t, 23, |x| x)[..], &self.kappa0].concat()
    }
    pub fn parse(b: &[u8]) -> Option<Export> {
        if b.len() != EXPORT {
            return None;
        }
        let t = unpack(&b[..4416], 23, |x| x);
        within(&t, 0, Q - 1).then(|| Export { t, kappa0: b[4416..].try_into().unwrap() })
    }
    pub fn h(&self) -> V6 {
        map(&self.t, |t| (t + 32) >> 6)
    }
    pub fn t_lo(&self) -> V6 {
        map(&self.t, |t| t - ((t + 32) >> 6 << 6))
    }
    pub fn salt(&self) -> B64 {
        f("salt", &[&self.kappa0, &pack(&self.t_lo(), 6, |x| x + 32)]).take()
    }
    pub fn lk(&self, p: &Params) -> Word {
        p.chain.h(tag::LK, &[&self.salt(), &planes6(&self.h(), 17)])
    }
}
#[derive(Clone)]
pub struct Shift {
    pub sr: B64,
    pub r: V10,
    pub e: V6,
    pub t1: V6,
    pub kd: Word,
}
/// One try of Rand.
pub fn shift(p: &Params, ex: &Export, theta: &B64, ob: &Word, n: u8) -> Option<Shift> {
    let sr = f("sr4", &[theta, &p.pid, &ex.kappa0, ob, &[n]]).take();
    let mut x = f("shift", &[&sr]);
    let r: V10 = from_fn(|_| {
        from_fn(|_| loop {
            let b = u16::from_le_bytes(x.take()) as i32;
            if b < 65280 {
                break b % 384 - 192;
            }
        })
    });
    let u = map(&p.f(&r, &ex.t), |v| md(v + 256));
    let (t1, e) = (map(&u, |v| v >> 9), map(&u, |v| (v & 511) - 256));
    let ok = within(&t1, 0, Q / 512 - 1) && (t::R1L..=t::R1H).contains(&sq(&r)) && (t::R2L..=t::R2H).contains(&sq(&map(&e, |v| 2 * v + 1)));
    ok.then(|| Shift { sr, r, e, kd: p.kd(n, &t1), t1 })
}
#[derive(Clone)]
pub struct Link {
    pub salt: B64,
    pub h: V6,
    pub t1: V6,
    pub r: V10,
    pub e: V6,
}
impl Link {
    pub fn new(ex: &Export, s: &Shift) -> Link {
        Link { salt: ex.salt(), h: ex.h(), t1: s.t1, r: s.r, e: zip(&s.e, &ex.t_lo(), |a, b| a - b) }
    }
    pub fn ranges(&self) -> bool {
        within(&self.r[..8], -192, 192)
            && within(&self.r[8..], -287, 287)
            && within(&self.e, -287, 287)
            && within(&self.h, 0, (1 << 17) - 1)
            && within(&self.t1, 0, (1 << 14) - 1)
    }
    pub fn capped(&self) -> bool {
        sq(&self.r) + sq(&self.e) <= CAP
    }
    pub fn equation(&self, p: &Params) -> bool {
        p.f(&self.r, &map(&self.h, |h| h << 6)) == zip(&self.t1, &self.e, |t, e| md((t << 9) + e))
    }
    pub fn holds(&self, p: &Params) -> bool {
        self.ranges() && self.capped() && self.equation(p)
    }
    pub fn lk(&self, p: &Params) -> Word {
        p.chain.h(tag::LK, &[&self.salt, &planes6(&self.h, 17)])
    }
}

/// About 2^(31 - e / 2^26).
#[inline(always)]
fn ex(e: u32) -> u32 {
    let f = (e << 6) as u64;
    let mut y = EC[7];
    for i in (0..7).rev() {
        y = EC[i].wrapping_sub((y as u64 * f >> 32) as u32)
    }
    y >> (e >> 26).min(31)
}
/// A number with a 192-bit mantissa. Every product is cut, never rounded.
#[derive(Clone, Copy)]
struct Big {
    m: [u64; 3],
    e: i32,
}
fn limbs(x: &[u32]) -> [u64; 3] {
    from_fn(|i| x[2 * i] as u64 | (x[2 * i + 1] as u64) << 32)
}
/// floor(m v / 2^32)
#[inline(always)]
fn by32(m: &[u64; 3], v: u32) -> [u64; 3] {
    let a = m[0] as u128 * v as u128;
    let b = m[1] as u128 * v as u128 + (a >> 64);
    let c = m[2] as u128 * v as u128 + (b >> 64);
    [(a as u64) >> 32 | (b as u64) << 32, (b as u64) >> 32 | (c as u64) << 32, (c >> 32) as u64]
}
impl Big {
    const ONE: Big = Big { m: [0, 0, 1 << 63], e: 1 };
    #[inline(always)]
    fn norm(&mut self) {
        let s = (self.m[2] | 1 << 32).leading_zeros();
        self.e -= s as i32;
        let m = self.m;
        self.m = [m[0] << s, m[1] << s | (m[0] >> 1) >> (63 - s), m[2] << s | (m[1] >> 1) >> (63 - s)]
    }
    #[inline(always)]
    fn times(&mut self, v: u32) {
        let s = v.leading_zeros();
        self.e += 32 - s as i32;
        self.m = by32(&self.m, v << s);
        self.norm()
    }
    fn mant(&mut self, b: &[u64; 3]) {
        let mut r = [0u64; 6];
        for i in 0..3 {
            let mut t = 0u128;
            for j in 0..3 {
                t += self.m[j] as u128 * b[i] as u128 + r[i + j] as u128;
                r[i + j] = t as u64;
                t >>= 64
            }
            r[i + 3] = t as u64
        }
        self.m = [r[3], r[4], r[5]]
    }
    /// 2^(-e / 2^30)
    fn exp(e: i64) -> Big {
        let f = (e as u32) << 2;
        let mut y = limbs(&EH[6 * 41..]);
        for i in (0..41).rev() {
            let (a, b) = (limbs(&EH[6 * i..]), by32(&y, f));
            let mut c = false;
            y = from_fn(|j| {
                let (d, u) = a[j].overflowing_sub(b[j]);
                let (d, v) = d.overflowing_sub(c as u64);
                c = u | v;
                d
            })
        }
        let mut y = Big { m: y, e: 1 - (e >> 30) as i32 };
        y.norm();
        y
    }
}
/// The exact test; None if num > den.
fn coin(u: &[u64; 3], mut den: Big, num: Big) -> Option<bool> {
    let r = |m: [u64; 3]| [m[2], m[1], m[0]];
    if (num.e, r(num.m)) > (den.e, r(den.m)) {
        return None;
    }
    den.mant(u);
    let s = (den.e - num.e) as usize;
    if s > 191 {
        return Some(false);
    }
    let g = |i: usize| num.m.get(i).copied().unwrap_or(0);
    let n: [u64; 3] = from_fn(|i| g(i + s / 64) >> (s % 64) | (g(i + s / 64 + 1) << 1) << (63 - s % 64));
    let mut c = 1i128;
    for i in 0..3 {
        c = (c + den.m[i] as i128 - n[i] as i128) >> 64
    }
    Some(c < 0)
}
/// The sum of a_j b_j over the integers. Floating point is exact here, since all sums stay below 2^53.
fn exact(a: &[Poly], b: &[Poly]) -> [i64; 256] {
    let mut o = [0f64; 256];
    for (a, b) in a.iter().zip(b) {
        let w: [f64; 512] = from_fn(|i| if i < 256 { -b[i] as f64 } else { b[i - 256] as f64 });
        for c in 0..4 {
            let mut s: [f64; 64] = o[64 * c..64 * c + 64].try_into().unwrap();
            for i in 0..256 {
                let (u, w) = (a[i] as f64, &w[256 + 64 * c - i..][..64]);
                for j in 0..64 {
                    s[j] = if cfg!(target_feature = "fma") { u.mul_add(w[j], s[j]) } else { u * w[j] + s[j] }
                }
            }
            o[64 * c..64 * c + 64].copy_from_slice(&s)
        }
    }
    o.map(|v| v as i64)
}
fn conj(a: &Poly) -> Poly {
    from_fn(|i| if i == 0 { a[0] } else { -a[256 - i] })
}
/// The 512 linear forms of the spectral test; form (a, t) is entry 128 t + a.
pub fn forms(z: &Poly) -> [i32; 512] {
    static C: [[i16; 128]; 448] = {
        let mut c = [[0; 128]; 448];
        let mut i = 0;
        while i < 448 * 128 {
            c[i / 128][i % 128] = CS[i / 128 * (2 * (i % 128) + 1) & 511] as i16;
            i += 1
        }
        c
    };
    let mut o = [0; 512];
    for (t, o) in o.chunks_exact_mut(128).enumerate() {
        for (z, c) in z.iter().zip(&C[64 * t..]) {
            for a in 0..128 {
                o[a] += z * c[a] as i32
            }
        }
    }
    o
}
fn spectral(z: &Poly) -> bool {
    forms(z).iter().all(|v| v.abs() as i64 <= t::T1C)
}
fn bucket(v: i32) -> usize {
    ((cen(v - GAM * hi(v)) + GAM / 2 + 1) * 16 / (GAM + 2)).max(0) as usize
}
fn encode(z0: &Poly, z1: &[Poly], hint: &V6, v: &V6) -> Option<Vec<u8>> {
    if !within(hint, -4, 3) || !within(z1, -1 << 16, (1 << 16) - 1) {
        return None;
    }
    let (mut x, mut o) = (1u32 << 23, Vec::with_capacity(1600));
    let mut put = |f: &[u32], s: i32| {
        let s = s as usize;
        let q = f[s + 1] - f[s];
        while x >= q << 16 {
            o.push(x as u8);
            x >>= 8
        }
        x = (x / q << 15) + x % q + f[s]
    };
    for (h, v) in hint.as_flattened().iter().zip(v.as_flattened()).rev() {
        put(&FH[9 * bucket(*v)..], h + 4)
    }
    for z in z1.as_flattened().iter().rev() {
        put(&FZ, (z >> 12) + 16)
    }
    for z in z0.iter().rev() {
        put(&F0, z + 8)
    }
    o.extend(x.to_le_bytes());
    o.reverse();
    if o.len() > CODE {
        return None;
    }
    o.resize(CODE, 0);
    Some([pack(z1, 12, |z| z & 4095), o].concat())
}

/// For tests: a fault that flips the top bit of the random word of one step (trial, step), and a signer without the verifier's tests.
#[derive(Clone, Copy, Default)]
pub struct Quirk {
    pub step: Option<(usize, usize)>,
    pub no_final: bool,
}
/// One trial: whether it passed the exact test, and the signature if it also passed the verifier's tests and fits.
fn trial(
    p: &Params,
    x: &[Poly; 16],
    xc: &[Poly; 16],
    gm: &[i64; 256],
    nrk: &V6,
    mu: &B64,
    st: &mut Streams,
    n: usize,
    q: Quirk,
) -> Result<(bool, Option<Vec<u8>>), Refusal> {
    let mut word = |i: usize| u32::from_le_bytes(st.get(n % 8, 4 * i + 4)[4 * i..4 * i + 4].try_into().unwrap());
    let (v, mut den, mut num) = (gm[0], Big::ONE, Big::ONE);
    let vq = v >> 4;
    let rv = (1u64 << 57) / vq as u64;
    let ie = (vq as u64 * CEC as u64).isqrt();
    let y0: Poly = from_fn(|i| {
        let u = word(i) as u64;
        let (mut j, mut c) = (0, M0[0] as u64);
        while u >= c {
            j += 1;
            c += M0[j] as u64
        }
        den.times(M0[j]);
        j as i32 - 32
    });
    // The high part x of a draw is 31 less the number of these sums that u reaches. Draws are evaluated 16 at a time.
    const CUM: [u32; 31] = {
        let mut c = [1; 31];
        let mut i = 1;
        while i < 31 {
            c[i] = c[i - 1] + MX[31 - i];
            i += 1
        }
        c
    };
    let (mut y, mut at, mut got) = ([ZP; 16], 256, 0);
    while got < 4096 {
        let w: [u32; 32] = from_fn(|i| word(at + i));
        let (u, b): ([u32; 16], [u32; 16]) = (from_fn(|i| w[2 * i]), from_fn(|i| w[2 * i + 1]));
        let mut x = [31u32; 16];
        for c in CUM {
            for i in 0..16 {
                x[i] -= (u[i] >= c) as u32
            }
        }
        let k: [u32; 16] = from_fn(|i| {
            let v = b[i] & 8191;
            ((ex((WT as u64 * v as u64 * (v + (x[i] << 14)) as u64 >> 4) as u32) >> 13) + 2).min(1 << 18)
        });
        for i in 0..16 {
            if got < 4096 {
                let (z, neg) = (((x[i] << 13) + (b[i] & 8191)) as i32, b[i] >> 13 & 1 == 1);
                at += 2;
                if b[i] >> 14 < k[i] && (z != 0 || !neg) {
                    den.times(MX[x[i] as usize]);
                    den.times(k[i]);
                    y[got / 256][got % 256] = if neg { -z } else { z };
                    got += 1
                }
            }
        }
    }
    let mut r32 = || {
        at += 1;
        word(at - 1)
    };
    let (n1, n0) = (sq(&y), sq(&[y0]));
    let mut bad = n1 + n0 > 1 << 40;
    let w = zip(&p.phi(nrk, &y0, &y), &from_fn(|k| y[10 + k]), |a, b| md(a + b));
    let w1 = map(&w, hi);
    let c = shake256(&[mu, &pack(&w1, 8, |x| x)]).take::<32>();
    let xy = exact(xc, &y);
    let mut g: [i64; 256] = from_fn(|i| WT * xy[i] + WZ * y0[i] as i64);
    let gw: [i64; 512] = from_fn(|i| if i < 256 { -gm[i] } else { gm[i - 256] });
    let (mut ey, mut ka) = (WT * n1 + WZ * n0, ZP);
    for i in 0..256 {
        let j = y0[i] as i64;
        let mut a = g[i] - j * v;
        if a.abs() >= 1 << 35 {
            bad = true;
            a = 0
        }
        let ct = ((a >> 4) * (rv >> 1) as i64 + (1 << 55)) >> 56;
        let ap = (a - ct * v) >> 4;
        let c0 = ((((ap * ap) as u64 >> 20) * rv >> 37) + 2) as i64;
        let tm = |d: i64| (ex((vq * d * d + 2 * ap * d + c0).min(0x7fffffff) as u32) as u64 * ie >> 31) as u32;
        let ci = (c[i / 8] >> (i % 8) & 1) as i64;
        let tms: [u32; 24] = from_fn(|d| {
            tm(if d < 8 {
                d as i64 - 8
            } else if d < 16 {
                d as i64 - 7
            } else {
                ct + ci + 2 * d as i64 - 40
            })
        });
        let kt: [u32; 17] = from_fn(|d| if d == 8 { 0 } else { tms[d - (d > 8) as usize].saturating_sub(DK as u32) });
        let mut kj = if j + ct == 0 {
            ((1u64 << 32) - kt.iter().map(|&k| k as u64).sum::<u64>()) as u32
        } else if (j + ct).abs() <= 8 {
            kt[(j + ct + 8) as usize]
        } else {
            0
        };
        let mut u = r32() as u64;
        if q.step == Some((n, i)) {
            u ^= 1 << 31
        }
        let (mut hs, mut jp, mut cum) = (0, j, 0);
        for s in 0..8 {
            let jj = -8 + ci + 2 * s;
            let h = (tms[16 + s as usize] as u64 * C2C as u64 >> 31) + DH as u64;
            if u >= cum && u < cum + h {
                jp = jj;
                hs = h as u32
            }
            cum += h
        }
        if hs == 0 || kj == 0 {
            bad = true;
            hs = 1;
            kj = 1
        }
        num.times(kj);
        den.times(hs);
        let k = jp - j;
        ka[i] = k as i32;
        ey += 2 * k * g[i] + k * k * v;
        for (a, b) in g.iter_mut().zip(&gw[256 - i..]) {
            *a += k * b
        }
    }
    let ez = Big::exp(ey);
    num.mant(&ez.m);
    num.e += ez.e;
    num.norm();
    num.mant(&limbs(&KM));
    num.e += KE as i32;
    num.norm();
    let u: [u32; 6] = from_fn(|_| r32());
    let pass = coin(&limbs(&u), den, num);
    if bad || !pass.ok_or(Refusal::Fault)? {
        return Ok((false, None));
    }
    let kh = ntt(&ka);
    for j in 0..16 {
        let d = mul(&kh, &x[j]);
        for i in 0..256 {
            y[j][i] += d[i]
        }
    }
    let z0: Poly = from_fn(|i| y0[i] + ka[i]);
    let vv = zip(&w, &from_fn(|k| y[10 + k]), |a, b| md(a - b));
    let rho = zip(&w1, &vv, |a, b| cen(GAM * a - b));
    if !within(&rho, -1 << 17, (1 << 17) - 1) || sq(&y[..10]) + sq(&rho) > B2S || !spectral(&z0) {
        if !q.no_final {
            return Ok((true, None));
        }
    }
    Ok((true, encode(&z0, &y[..10], &zip(&w1, &vv, |a, b| (a - hi(b) + 384) % 256 - 128), &vv)))
}
/// Signs mu. With replay, the accepted trial is computed again and compared. Returns the signature and the number of trials.
pub fn sign(p: &Params, k: &Secret, s: &Shift, build: &Word, mu: &B64, rnd: &Word, replay: bool, q: Quirk) -> Result<(Vec<u8>, usize), Refusal> {
    counted(p, k, s, build, mu, rnd, replay, q).map(|r| (r.0, r.1))
}
/// The same, with the number of trials that passed the exact test.
pub fn counted(p: &Params, k: &Secret, s: &Shift, build: &Word, mu: &B64, rnd: &Word, replay: bool, q: Quirk) -> Result<(Vec<u8>, usize, usize), Refusal> {
    let x: [Poly; 16] = from_fn(|j| from_fn(|i| if j < 10 { k.s[j][i] + s.r[j][i] } else { k.s[j][i] - s.e[j - 10][i] }));
    let xc = from_fn(|j| conj(&x[j]));
    let mut gm = exact(&xc, &x).map(|v| WT * v);
    gm[0] += WZ;
    let (xh, nrk) = (nttv(&x), p.neg_rk(&s.t1));
    let co = f("coin4", &[&p.pid, &k.k0, build, &f("mask-salt", &[&s.sr]).take::<64>(), mu, rnd]).take();
    let (mut st, mut passed) = (Streams::new(&co, 0), 0);
    for n in 0..512 {
        if n > 0 && n % 8 == 0 {
            st = Streams::new(&co, n)
        }
        let (pass, g) = trial(p, &xh, &xc, &gm, &nrk, mu, &mut st, n, q)?;
        passed += pass as usize;
        let Some(g) = g else { continue };
        if replay && trial(p, &xh, &xc, &gm, &nrk, mu, &mut Streams::new(&co, n - n % 8), n, Quirk::default())?.1.as_ref() != Some(&g) {
            return Err(Refusal::Fault);
        }
        return Ok((g, n + 1, passed));
    }
    Err(Refusal::Trials)
}

/// A witness of the signature relation: A z1 + rho - z0 (512 t1 - b0) = gamma w1.
#[derive(Clone)]
pub struct RowWitness {
    pub t1: V6,
    pub z0: Poly,
    pub z1: V10,
    pub rho: V6,
    pub w1: V6,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Check {
    T1,
    Canonical,
    Range,
    Norm,
    Spectral,
    Parity,
}
pub fn verify(p: &Params, row: &[u8], m: &Word, n: u8) -> Option<RowWitness> {
    verify_without(p, row, m, n, None)
}
pub fn verify_without(p: &Params, row: &[u8], m: &Word, n: u8, off: Option<Check>) -> Option<RowWitness> {
    let need = |c: Check, b: bool| (b || off == Some(c)).then_some(());
    if row.len() != ROW {
        return None;
    }
    let (t1, sig) = (parse_key(&row[..KEY]), &row[KEY..]);
    need(Check::T1, within(&t1, 0, Q / 512 - 1))?;
    let mut x = u32::from_be_bytes(sig[3840..3844].try_into().unwrap());
    if x < 1 << 23 || x >> 31 != 0 {
        return None;
    }
    let mut it = sig[3844..].iter();
    let mut get = |f: &[u32]| {
        let v = x & 32767;
        let s = f[1..].iter().position(|&c| c > v).unwrap();
        x = (f[s + 1] - f[s]) * (x >> 15) + v - f[s];
        while x < 1 << 23 {
            x = x << 8 | *it.next()? as u32
        }
        Some(s as i32)
    };
    let (mut z0, mut z1, mut hint): (Poly, V10, V6) = (ZP, unpack(&sig[..3840], 12, |x| x), [ZP; 6]);
    for z in &mut z0 {
        *z = get(&F0)? - 8
    }
    for z in z1.as_flattened_mut() {
        *z += (get(&FZ)? - 16) << 12
    }
    let v = p.phi(&p.neg_rk(&t1), &z0, &z1);
    for (h, v) in hint.as_flattened_mut().iter_mut().zip(v.as_flattened()) {
        *h = get(&FH[9 * bucket(*v)..])? - 4
    }
    need(Check::Canonical, encode(&z0, &z1, &hint, &v).as_deref() == Some(sig))?;
    let w1 = zip(&v, &hint, |v, h| (hi(v) + h) & 255);
    let rho = zip(&w1, &v, |w, v| cen(GAM * w - v));
    need(Check::Range, within(&rho, -1 << 17, (1 << 17) - 1))?;
    need(Check::Norm, sq(&z1) + sq(&rho) <= B2S)?;
    need(Check::Spectral, spectral(&z0))?;
    let c = shake256(&[&p.mu(&p.kd(n, &t1), m, n), &pack(&w1, 8, |x| x)]).take::<32>();
    need(Check::Parity, (0..256).all(|i| (z0[i] ^ (c[i / 8] >> (i % 8)) as i32) & 1 == 0))?;
    Some(RowWitness { t1, z0, z1, rho, w1 })
}

#[derive(Clone, PartialEq, Debug)]
pub struct Request {
    pub theta: B64,
    pub ob: Word,
    pub n: u8,
    pub kd: Word,
    pub m: Word,
}
impl Request {
    pub fn bytes(&self) -> Vec<u8> {
        [&[4][..], &self.theta, &self.ob, &[self.n], &self.kd, &self.m].concat()
    }
    pub fn parse(b: &[u8]) -> Option<Request> {
        (b.len() == 162 && b[0] == 4).then(|| Request {
            theta: b[1..65].try_into().unwrap(),
            ob: b[65..97].try_into().unwrap(),
            n: b[97],
            kd: b[98..130].try_into().unwrap(),
            m: b[130..].try_into().unwrap(),
        })
    }
    pub fn shift(&self, p: &Params, ex: &Export) -> Option<Shift> {
        shift(p, ex, &self.theta, &self.ob, self.n).filter(|s| s.kd == self.kd)
    }
}
/// The host's draw: fresh theta until a try passes and its witness meets the cap. Returns the number of tries too.
pub fn draw(p: &Params, ex: &Export, ob: &Word, n: u8, rng: &mut Xof) -> (B64, Shift, usize) {
    (1..)
        .find_map(|i| {
            let th = rng.take();
            shift(p, ex, &th, ob, n).filter(|s| Link::new(ex, s).capped()).map(|s| (th, s, i))
        })
        .unwrap()
}
/// The tag that a reply carries; the holder of the export can compute it in advance.
pub fn reply_tag(p: &Params, kappa0: &B64, s: &Shift, m: &Word, n: u8) -> B64 {
    f("tag", &[kappa0, &s.sr, &p.mu(&s.kd, m, n)]).take()
}
/// The device: the reply (signature and tag) and the number of trials.
pub fn answer(p: &Params, seed: &Word, build: &Word, rnd: &Word, q: &Request, quirk: Quirk, replay: bool) -> Result<(Vec<u8>, usize), Refusal> {
    let k = Secret::new(p, seed);
    let s = q.shift(p, &k.export(p)).ok_or(Refusal::Key)?;
    let (g, n) = sign(p, &k, &s, build, &p.mu(&s.kd, &q.m, q.n), rnd, replay, quirk)?;
    Ok(([&g[..], &reply_tag(p, &k.kappa0, &s, &q.m, q.n)].concat(), n))
}
