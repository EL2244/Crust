//! ML-KEM-1024 (FIPS 203), with K-PKE exposed and batched.
//!
//! A batch holds L polynomials with their coefficients interleaved, so every step of the transform is one loop over
//! contiguous words. The signed Montgomery reduction is Seiler's (ePrint 2018/039); Barrett reduction uses round(2^26 / q), as CRYSTALS-Kyber does.
//! Apart from sampling the matrix, no branch, index or division depends on data.
use crate::keccak::*;

pub const Q: i16 = 3329;
pub const EK: usize = 1568;
pub const CT: usize = 1568;
const QINV: i16 = -3327;
pub type B32 = [u8; 32];

#[derive(Clone)]
#[repr(align(64))]
pub struct Batch<const L: usize>(pub [[i16; L]; 256]);

/// Eight vectors of four polynomials in the transform's domain: `t[i][k][l]` holds coefficients 2i and 2i + 1 of
/// polynomial k of vector l. The first 64 bytes stay unused, since a free of the block before reads them (bench/ct).
#[derive(Clone)]
#[repr(C, align(64))]
pub struct Table([u8; 64], pub [[[[i16; 2]; 8]; 4]; 128]);

/// A ciphertext, unpacked.
#[derive(Clone, PartialEq, Debug)]
pub struct Inner { pub u: [u16; 1024], pub v: [u8; 256] }

const fn pow17(mut e: usize) -> i32 { let mut r = 1; while e > 0 { r = r * 17 % Q as i32; e -= 1; } r }
const fn rev7(i: usize) -> usize { (i as u8).reverse_bits() as usize >> 1 }
/// x 2^16 mod q, centered.
const fn mont_form(x: i32) -> i16 { let y = (x << 16) % Q as i32; (if y > Q as i32 / 2 { y - Q as i32 } else { y }) as i16 }
const ZETA: [i16; 128] = { let mut z = [0; 128]; let mut i = 0; while i < 128 { z[i] = mont_form(pow17(rev7(i))); i += 1; } z };
const GAMMA: [i16; 128] = { let mut z = [0; 128]; let mut i = 0; while i < 128 { z[i] = mont_form(pow17(2 * rev7(i) + 1)); i += 1; } z };
/// 2^32 / 128 mod q: undoes the transform's factor and one Montgomery reduction.
const SCALE: i16 = 1441;

#[inline(always)] fn mulhi(a: i16, b: i16) -> i16 { ((a as i32 * b as i32) >> 16) as i16 }
/// a z / 2^16 mod q, of size below q.
#[inline(always)] pub fn mont(a: i16, z: i16) -> i16 { mulhi(a, z) - mulhi(a.wrapping_mul(z.wrapping_mul(QINV)), Q) }
/// a / 2^16 mod q, of size below q for |a| < 2^15 q.
#[inline(always)] pub fn mont32(a: i32) -> i16 { ((a - (a as i16).wrapping_mul(QINV) as i32 * Q as i32) >> 16) as i16 }
/// a mod q, centered.
#[inline(always)] pub fn barrett(a: i16) -> i16 { a.wrapping_sub(((mulhi(a, 20159) + 512) >> 10).wrapping_mul(Q)) }
/// a mod q in [0, q).
#[inline(always)] pub fn freeze(a: i16) -> u16 { let a = barrett(a); (a + (a >> 15 & Q)) as u16 }
/// Compress_d for x in [0, q), d <= 11.
#[inline(always)] pub fn compress<const D: u32>(x: u16) -> u16 {
    ((((x as u64) << D) + 1664) * 20642679 >> 36) as u16 & ((1 << D) - 1)
}
/// Compress_1(x), which is 1 exactly when 833 <= x <= 2496.
#[inline(always)] pub fn message_bit(x: i16) -> u16 { ((832 - x) & (x - 2497)) as u16 >> 15 }
#[inline(always)] pub fn decompress<const D: u32>(y: u16) -> i16 { ((y as u32 * Q as u32 + (1 << (D - 1))) >> D) as i16 }

#[inline(always)]
fn forward<const L: usize, const LEN: usize>(a: &mut Batch<L>) {
    for (g, block) in a.0.chunks_exact_mut(2 * LEN).enumerate() {
        let z = ZETA[128 / LEN + g];
        let (lo, hi) = block.as_flattened_mut().split_at_mut(LEN * L);
        for j in 0..LEN * L { let t = mont(hi[j], z); hi[j] = lo[j] - t; lo[j] += t; }
    }
}
#[inline(always)]
fn backward<const L: usize, const LEN: usize, const REDUCE: bool>(a: &mut Batch<L>) {
    for (g, block) in a.0.chunks_exact_mut(2 * LEN).enumerate() {
        let z = ZETA[256 / LEN - 1 - g];
        let (lo, hi) = block.as_flattened_mut().split_at_mut(LEN * L);
        for j in 0..LEN * L {
            let (s, t) = (lo[j] + hi[j], hi[j] - lo[j]);
            lo[j] = if REDUCE { barrett(s) } else { s };
            hi[j] = mont(t, z);
        }
    }
}
/// NTT, for inputs of size below q; outputs are centered.
pub fn ntt<const L: usize>(a: &mut Batch<L>) {
    forward::<L, 128>(a); forward::<L, 64>(a); forward::<L, 32>(a); forward::<L, 16>(a);
    forward::<L, 8>(a); forward::<L, 4>(a); forward::<L, 2>(a);
    for x in a.0.as_flattened_mut() { *x = barrett(*x); }
}
/// 2^16 times the inverse NTT, for inputs of size below q; so are the outputs.
pub fn intt<const L: usize>(a: &mut Batch<L>) {
    backward::<L, 2, false>(a); backward::<L, 4, false>(a); backward::<L, 8, true>(a);
    backward::<L, 16, false>(a); backward::<L, 32, false>(a); backward::<L, 64, true>(a);
    backward::<L, 128, false>(a);
    for x in a.0.as_flattened_mut() { *x = mont(*x, SCALE); }
}
/// The inner products of x with the eight vectors of t, divided by 2^16, in the transform's domain.
pub fn dot(t: &Table, x: &Batch<4>) -> Batch<8> {
    let mut o = Batch([[0; 8]; 256]);
    for i in 0..128 {
        let (x0, x1) = (x.0[2 * i], x.0[2 * i + 1]);
        let x1g = x1.map(|y| mont(y, GAMMA[i]));
        let (mut c0, mut c1) = ([0i32; 8], [0i32; 8]);
        for k in 0..4 {
            madd(&mut c0, &t.1[i][k], x0[k], x1g[k]);
            madd(&mut c1, &t.1[i][k], x1[k], x0[k]);
        }
        o.0[2 * i] = c0.map(mont32);
        o.0[2 * i + 1] = c1.map(mont32);
    }
    o
}
/// c[l] += t[l][0] a + t[l][1] b
#[inline(always)]
fn madd(c: &mut [i32; 8], t: &[[i16; 2]; 8], a: i16, b: i16) {
    use std::{arch::x86_64::*, mem::transmute};
    let ab = (b as i32) << 16 | a as u16 as i32;
    #[cfg(target_feature = "avx2")]
    unsafe { *c = transmute(_mm256_add_epi32(transmute(*c), _mm256_madd_epi16(transmute(*t), _mm256_set1_epi32(ab)))) }
    #[cfg(not(target_feature = "avx2"))]
    unsafe {
        let (s, t): ([__m128i; 2], [__m128i; 2]) = (transmute(*c), transmute(*t));
        *c = transmute([0, 1].map(|h| _mm_add_epi32(s[h], _mm_madd_epi16(t[h], _mm_set1_epi32(ab)))))
    }
}

/// SamplePolyCBD_2 on PRF(seed, first), ..., PRF(seed, first + 7).
pub fn noise8(seed: &B32, first: u8) -> Batch<8> {
    let msg: [[u8; 33]; 8] = std::array::from_fn(|l| { let mut m = [first + l as u8; 33]; m[..32].copy_from_slice(seed); m });
    let s = absorb8(&[0; 25], 136, 31, &msg);
    let mut o = Batch([[0; 8]; 256]);
    for w in 0..16 {
        let pairs = s[w].map(|x| (x & 0x5555555555555555) + (x >> 1 & 0x5555555555555555));
        for n in 0..16 { o.0[16 * w + n] = pairs.map(|p| (p >> (4 * n) & 3) as i16 - (p >> (4 * n + 2) & 3) as i16); }
    }
    o
}
/// The same for one PRF call.
pub fn noise1(seed: &B32, n: u8) -> [i16; 256] {
    let mut b = [0; 128];
    sponge(136, 31, &[seed, &[n]], &mut b);
    let mut o = [0; 256];
    for i in 0..128 {
        let p = (b[i] & 0x55) + (b[i] >> 1 & 0x55);
        o[2 * i] = (p & 3) as i16 - (p >> 2 & 3) as i16;
        o[2 * i + 1] = (p >> 4 & 3) as i16 - (p >> 6) as i16;
    }
    o
}
/// SampleNTT on rho || j || i for all (i, j); entry 4 i + j is A[i][j]. Its time depends on rho.
pub fn matrix(rho: &[u8]) -> Box<[[i16; 256]; 16]> {
    let mut a = Box::new([[0; 256]; 16]);
    for half in 0..2 {
        let msg: [[u8; 34]; 8] = std::array::from_fn(|l| {
            let (mut m, e) = ([0; 34], 8 * half + l);
            m[..32].copy_from_slice(rho);
            (m[32], m[33]) = (e as u8 % 4, e as u8 / 4);
            m
        });
        let mut s = absorb8(&[0; 25], 168, 31, &msg);
        let mut count = [0; 8];
        loop {
            for (l, block) in read8::<168>(&s).iter().enumerate() {
                let (mut buf, mut n) = ([0i16; 113], 0);
                for c in block.chunks_exact(3) {
                    for x in [c[0] as i16 | (c[1] as i16 & 15) << 8, c[1] as i16 >> 4 | (c[2] as i16) << 4] {
                        buf[n] = x;
                        n += (x < Q) as usize;
                    }
                }
                let n = n.min(256 - count[l]);
                a[8 * half + l][count[l]..count[l] + n].copy_from_slice(&buf[..n]);
                count[l] += n;
            }
            if count == [256; 8] { break }
            permute8(&mut s);
        }
    }
    a
}

fn unpack<const D: usize>(b: &[u8], out: &mut [u16]) {
    for (c, o) in b.chunks_exact(D).zip(out.chunks_exact_mut(8)) {
        let mut w = [0; 16];
        w[..D].copy_from_slice(c);
        let w = u128::from_le_bytes(w);
        for j in 0..8 { o[j] = (w >> (D * j)) as u16 & ((1 << D) - 1); }
    }
}
fn pack<const D: usize>(a: &[u16], out: &mut [u8]) {
    for (c, o) in a.chunks_exact(8).zip(out.chunks_exact_mut(D)) {
        let w = (0..8).fold(0u128, |w, j| w | (c[j] as u128) << (D * j));
        o.copy_from_slice(&w.to_le_bytes()[..D]);
    }
}
impl Inner {
    pub fn from_bytes(ct: &[u8]) -> Inner {
        let (mut u, mut v) = ([0; 1024], [0; 256]);
        unpack::<11>(&ct[..1408], &mut u);
        unpack::<5>(&ct[1408..CT], &mut v);
        Inner { u, v: v.map(|x| x as u8) }
    }
    pub fn to_bytes(&self) -> [u8; CT] {
        let mut o = [0; CT];
        pack::<11>(&self.u, &mut o[..1408]);
        pack::<5>(&self.v.map(|x| x as u16), &mut o[1408..]);
        o
    }
    /// Equality, reading everything.
    pub fn same(&self, b: &Inner) -> bool {
        let x = self.u.iter().zip(&b.u).fold(0, |t, (x, y)| t | x ^ y);
        x | self.v.iter().zip(&b.v).fold(0, |t, (x, y)| t | x ^ y) as u16 == 0
    }
}

impl Table {
    pub fn zero() -> Box<Table> { Box::new(Table([0; 64], [[[[0; 2]; 8]; 4]; 128])) }
    fn set(&mut self, lane: usize, k: usize, p: impl Fn(usize) -> i16) {
        for i in 0..128 { self.1[i][k][lane] = [p(2 * i), p(2 * i + 1)]; }
    }
    /// Puts the secret vector s in one lane.
    pub fn set_secret(&mut self, lane: usize, s: &Batch<4>) { for k in 0..4 { self.set(lane, k, |i| s.0[i][k]); } }
    /// The table with which K-PKE encrypts under ek: t in lane 0 and the columns of A in lanes 4 to 7.
    pub fn of_key(ek: &[u8]) -> Box<Table> {
        let (mut t, mut o, a) = ([0; 1024], Table::zero(), matrix(&ek[1536..EK]));
        unpack::<12>(&ek[..1536], &mut t);
        for k in 0..4 {
            o.set(0, k, |i| barrett(t[256 * k + i] as i16));
            for j in 0..4 { o.set(4 + j, k, |i| a[4 * k + j][i]); }
        }
        o
    }
    /// self |= b & mask
    pub fn or_masked(&mut self, b: &Table, mask: i16) {
        let (x, y) = (self.1.as_flattened_mut().as_flattened_mut(), b.1.as_flattened().as_flattened());
        for (x, y) in x.as_flattened_mut().iter_mut().zip(y.as_flattened()) { *x |= *y & mask; }
    }
}

/// The modulus check of FIPS 203 on an encapsulation key.
pub fn check_key(ek: &[u8]) -> bool {
    if ek.len() != EK { return false }
    let mut t = [0; 1024];
    unpack::<12>(&ek[..1536], &mut t);
    t.iter().fold(0, |bad, x| bad | (Q - 1 - *x as i16) >> 15) == 0
}

/// K-PKE.Encrypt.
pub fn encrypt(key: &Table, m: &B32, r: &B32) -> Inner {
    let (e, e2) = (noise8(r, 0), noise1(r, 8));
    let mut y = Batch([[0; 4]; 256]);
    for i in 0..256 { y.0[i].copy_from_slice(&e.0[i][..4]); }
    ntt(&mut y);
    let mut w = dot(key, &y);
    intt(&mut w);
    let (mut u, mut v) = ([[0; 8]; 256], [0; 256]);
    for i in 0..256 {
        v[i] = w.0[i][0] + e2[i] + (1665 & -((m[i / 8] >> (i % 8) & 1) as i16));
        for l in 0..8 { u[i][l] = compress::<11>(freeze(w.0[i][l] + e.0[i][l])); }
    }
    Inner { u: std::array::from_fn(|i| u[i % 256][4 + i / 256]), v: v.map(|x| compress::<5>(freeze(x)) as u8) }
}
/// The part of K-PKE.Decrypt that needs no key.
pub fn prepare(ct: &Inner) -> Batch<4> {
    let mut u = Batch([[0; 4]; 256]);
    for i in 0..256 { for k in 0..4 { u.0[i][k] = decompress::<11>(ct.u[256 * k + i]); } }
    ntt(&mut u);
    u
}
/// K-PKE.Decrypt under the eight secret keys of a table.
pub fn decrypt8(keys: &Table, u: &Batch<4>, ct: &Inner) -> [B32; 8] {
    let mut w = dot(keys, u);
    intt(&mut w);
    let mut bytes = [[0u16; 8]; 32];
    for i in 0..256 {
        let v = decompress::<5>(ct.v[i] as u16);
        for l in 0..8 {
            bytes[i / 8][l] |= message_bit(freeze(v - w.0[i][l]) as i16) << (i % 8);
        }
    }
    std::array::from_fn(|l| std::array::from_fn(|b| bytes[b][l] as u8))
}
/// K-PKE.KeyGen: the encapsulation key and the secret vector.
pub fn pke_keygen(d: &[u8]) -> (Vec<u8>, Batch<4>) {
    let g = sha3_512(&[d, &[4]]);
    let (a, mut se) = (matrix(&g[..32]), noise8(g[32..].try_into().unwrap(), 0));
    ntt(&mut se);
    let (mut s, mut rows) = (Batch([[0; 4]; 256]), Table::zero());
    for i in 0..256 { s.0[i].copy_from_slice(&se.0[i][..4]); }
    for k in 0..4 { for j in 0..4 { rows.set(4 + j, k, |i| a[4 * j + k][i]); } }
    let p = dot(&rows, &s);
    // 1353 = 2^32 mod q
    let t: [u16; 1024] = std::array::from_fn(|i| freeze(mont(p.0[i % 256][4 + i / 256], 1353) + se.0[i % 256][4 + i / 256]));
    let mut ek = vec![0; EK];
    pack::<12>(&t, &mut ek[..1536]);
    ek[1536..].copy_from_slice(&g[..32]);
    (ek, s)
}

/// The three algorithms of ML-KEM-1024, called whole.
pub trait MlKem {
    const NAME: &'static str;
    type Dk: Send + Sync;
    /// KeyGen_internal(d, z) on the halves of `seed`.
    fn keygen(seed: &[u8; 64]) -> (Self::Dk, Vec<u8>);
    /// Encaps_internal: the shared key and the ciphertext.
    fn encaps(ek: &[u8], m: &B32) -> (B32, [u8; CT]);
    fn decaps(dk: &Self::Dk, ct: &[u8; CT]) -> B32;
}

/// This file's code. A decapsulation key keeps its matrix expanded.
pub struct Own;
pub struct OwnDk { s: Box<Table>, key: Box<Table>, h: B32, z: B32 }
impl OwnDk {
    /// From the 3,168 bytes of FIPS 203.
    pub fn from_bytes(dk: &[u8]) -> OwnDk {
        let (mut t, mut s) = ([0; 1024], Table::zero());
        unpack::<12>(&dk[..1536], &mut t);
        for k in 0..4 { s.set(0, k, |i| barrett(t[256 * k + i] as i16)) }
        OwnDk { s, key: Table::of_key(&dk[1536..3104]), h: dk[3104..3136].try_into().unwrap(), z: dk[3136..].try_into().unwrap() }
    }
}
impl MlKem for Own {
    const NAME: &'static str = "own";
    type Dk = OwnDk;
    fn keygen(seed: &[u8; 64]) -> (OwnDk, Vec<u8>) {
        let (ek, secret) = pke_keygen(&seed[..32]);
        let mut s = Table::zero();
        s.set_secret(0, &secret);
        (OwnDk { s, key: Table::of_key(&ek), h: sha3_256(&ek), z: seed[32..].try_into().unwrap() }, ek)
    }
    fn encaps(ek: &[u8], m: &B32) -> (B32, [u8; CT]) {
        let g = sha3_512(&[m, &sha3_256(ek)]);
        (g[..32].try_into().unwrap(), encrypt(&Table::of_key(ek), m, g[32..].try_into().unwrap()).to_bytes())
    }
    fn decaps(dk: &OwnDk, ct: &[u8; CT]) -> B32 {
        let c = Inner::from_bytes(ct);
        let m = decrypt8(&dk.s, &prepare(&c), &c)[0];
        let (g, mut reject) = (sha3_512(&[&m, &dk.h]), [0; 32]);
        sponge(136, 31, &[&dk.z, ct], &mut reject);
        let ok = crate::hash::mask8(encrypt(&dk.key, &m, g[32..].try_into().unwrap()).same(&c));
        std::array::from_fn(|i| g[i] & ok | reject[i] & !ok)
    }
}

/// The portable `ml-kem` crate.
pub struct Crate;
impl MlKem for Crate {
    const NAME: &'static str = "ml-kem crate";
    type Dk = ml_kem::ml_kem_1024::DecapsulationKey;
    fn keygen(seed: &[u8; 64]) -> (Self::Dk, Vec<u8>) {
        use ml_kem::KeyExport;
        let dk = Self::Dk::from_seed((*seed).into());
        let ek = dk.encapsulation_key().to_bytes().to_vec();
        (dk, ek)
    }
    fn encaps(ek: &[u8], m: &B32) -> (B32, [u8; CT]) {
        let (k, ct) = delivery::slot::encaps(ek, m);
        (k, ct.try_into().unwrap())
    }
    fn decaps(dk: &Self::Dk, ct: &[u8; CT]) -> B32 {
        use ml_kem::Decapsulate;
        dk.decapsulate(ct[..].try_into().unwrap()).into()
    }
}
