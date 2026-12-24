//! FIPS 202 sponges, and the oracle F (cSHAKE256 with a tag).
const RC: [u64; 24] = [
    1,
    0x8082,
    0x800000000000808a,
    0x8000000080008000,
    0x808b,
    0x80000001,
    0x8000000080008081,
    0x8000000000008009,
    0x8a,
    0x88,
    0x80008009,
    0x8000000a,
    0x8000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x80000001,
    0x8000000080008008,
];
const RO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
macro_rules! each {
    ($i:ident, $e:expr) => { each!($i, $e, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24) };
    ($i:ident, $e:expr, $($n:literal)*) => { $({ const $i: usize = $n; $e; })* };
}
/// The permutation, on any type of lane: xor of three, rotation, chi and a constant.
macro_rules! rounds {
    ($a:ident, $x3:expr, $rol:ident, $chi:expr, $k:expr) => {
        for r in RC {
            let z = $k(0);
            let mut c = [z; 5];
            let mut d = [z; 5];
            let mut b = [z; 25];
            each!(
                I,
                if I < 5 {
                    c[I % 5] = $x3($x3($a[I % 5], $a[I % 5 + 5], $a[I % 5 + 10]), $a[I % 5 + 15], $a[I % 5 + 20])
                }
            );
            each!(
                I,
                if I < 5 {
                    d[I % 5] = $rol!(c[(I + 1) % 5], 1)
                }
            );
            each!(I, b[I / 5 + 5 * ((2 * (I % 5) + 3 * (I / 5)) % 5)] = $rol!($x3($a[I], c[(I + 4) % 5], d[I % 5]), RO[I]));
            each!(I, $a[I] = $chi(b[I], b[I / 5 * 5 + (I + 1) % 5], b[I / 5 * 5 + (I + 2) % 5]));
            $a[0] = $x3($a[0], $k(r), z);
        }
    };
}
#[cfg(not(target_feature = "avx512vl"))]
mod lanes {
    use super::*;
    macro_rules! rol {
        ($v:expr, $n:expr) => {
            u64::rotate_left($v, $n)
        };
    }
    pub fn f1600(s: &mut [u64; 25]) {
        let mut a = *s;
        rounds!(a, |x: u64, y: u64, z: u64| x ^ y ^ z, rol, |x: u64, y: u64, z: u64| x ^ !y & z, |r: u64| r);
        *s = a
    }
    pub fn f1600x8(s: &mut [[u64; 8]; 25]) {
        for j in 0..8 {
            let mut a = s.map(|l| l[j]);
            f1600(&mut a);
            for i in 0..25 {
                s[i][j] = a[i]
            }
        }
    }
}
#[cfg(target_feature = "avx512vl")]
mod lanes {
    use super::*;
    use std::arch::x86_64::*;
    macro_rules! rol1 {
        ($v:expr, $n:expr) => {
            _mm_rol_epi64::<{ $n as i32 }>($v)
        };
    }
    macro_rules! rol8 {
        ($v:expr, $n:expr) => {
            _mm512_rol_epi64::<{ $n as i32 }>($v)
        };
    }
    pub fn f1600(s: &mut [u64; 25]) {
        unsafe {
            let mut a = s.map(|v| _mm_cvtsi64_si128(v as i64));
            rounds!(a, _mm_ternarylogic_epi64::<0x96>, rol1, _mm_ternarylogic_epi64::<0xd2>, |r: u64| _mm_cvtsi64_si128(r as i64));
            *s = a.map(|v| _mm_cvtsi128_si64(v) as u64);
        }
    }
    pub fn f1600x8(s: &mut [[u64; 8]; 25]) {
        unsafe {
            let mut a: [__m512i; 25] = std::mem::transmute(*s);
            rounds!(a, _mm512_ternarylogic_epi64::<0x96>, rol8, _mm512_ternarylogic_epi64::<0xd2>, |r: u64| _mm512_set1_epi64(r as i64));
            *s = std::mem::transmute(a);
        }
    }
}
pub use lanes::{f1600, f1600x8};

/// The eight streams SHAKE256(seed, first + j as two bytes), made side by side as they are read.
pub struct Streams {
    a: [[u64; 8]; 25],
    out: [Vec<u8>; 8],
}
impl Streams {
    pub fn new(seed: &[u8; 64], first: usize) -> Streams {
        let mut a = [[0; 8]; 25];
        for i in 0..8 {
            a[i] = [u64::from_le_bytes(seed[8 * i..8 * i + 8].try_into().unwrap()); 8];
            a[8][i] = (first + i) as u16 as u64 | 0x1f << 16
        }
        a[16] = [1 << 63; 8];
        Streams { a, out: Default::default() }
    }
    /// At least the first n bytes of stream j.
    #[inline]
    pub fn get(&mut self, j: usize, n: usize) -> &[u8] {
        while self.out[j].len() < n {
            f1600x8(&mut self.a);
            for (j, o) in self.out.iter_mut().enumerate() {
                o.extend(std::array::from_fn::<_, 17, _>(|i| self.a[i][j].to_le_bytes()).as_flattened())
            }
        }
        &self.out[j]
    }
}

/// A sponge: absorb, finish, then read.
#[derive(Clone)]
pub struct Xof {
    a: [u64; 25],
    rate: usize,
    i: usize,
    pub calls: usize,
}
impl Xof {
    pub fn new(rate: usize) -> Xof {
        Xof { a: [0; 25], rate, i: 0, calls: 0 }
    }
    fn perm(&mut self) {
        f1600(&mut self.a);
        self.i = 0;
        self.calls += 1;
    }
    pub fn absorb(&mut self, mut m: &[u8]) -> &mut Self {
        while !m.is_empty() {
            if self.i % 8 == 0 && m.len() >= 8 {
                self.a[self.i / 8] ^= u64::from_le_bytes(m[..8].try_into().unwrap());
                self.i += 8;
                m = &m[8..];
            } else {
                self.a[self.i / 8] ^= (m[0] as u64) << (8 * (self.i % 8));
                self.i += 1;
                m = &m[1..];
            }
            if self.i == self.rate {
                self.perm()
            }
        }
        self
    }
    fn finish(mut self, dom: u8) -> Xof {
        self.a[self.i / 8] ^= (dom as u64) << (8 * (self.i % 8));
        self.a[self.rate / 8 - 1] ^= 1 << 63;
        self.perm();
        self
    }
    pub fn byte(&mut self) -> u8 {
        if self.i == self.rate {
            self.perm()
        }
        let b = (self.a[self.i / 8] >> (8 * (self.i % 8))) as u8;
        self.i += 1;
        b
    }
    pub fn fill(&mut self, mut o: &mut [u8]) {
        while !o.is_empty() {
            if self.i == self.rate {
                self.perm()
            }
            if self.i % 8 == 0 && o.len() >= 8 {
                o[..8].copy_from_slice(&self.a[self.i / 8].to_le_bytes());
                self.i += 8;
                o = &mut o[8..];
            } else {
                o[0] = self.byte();
                o = &mut o[1..];
            }
        }
    }
    pub fn take<const N: usize>(&mut self) -> [u8; N] {
        let mut o = [0; N];
        self.fill(&mut o);
        o
    }
    pub fn vec(&mut self, n: usize) -> Vec<u8> {
        let mut o = vec![0; n];
        self.fill(&mut o);
        o
    }
}
fn sponge(mut x: Xof, m: &[&[u8]], dom: u8) -> Xof {
    for p in m {
        x.absorb(p);
    }
    x.finish(dom)
}
pub fn shake128(m: &[&[u8]]) -> Xof {
    sponge(Xof::new(168), m, 0x1f)
}
pub fn shake256(m: &[&[u8]]) -> Xof {
    sponge(Xof::new(136), m, 0x1f)
}
/// cSHAKE256 with an empty function name and a customization string shorter than 32 bytes.
pub fn cshake256(s: &[u8], m: &[&[u8]]) -> Xof {
    assert!(s.len() < 32);
    let mut b = [0u8; 136];
    b[..6].copy_from_slice(&[1, 136, 1, 0, 1, 8 * s.len() as u8]);
    b[6..6 + s.len()].copy_from_slice(s);
    let mut x = Xof::new(136);
    x.absorb(&b);
    sponge(x, m, 4)
}
/// The oracle F(tag; parts).
pub fn f(tag: &str, m: &[&[u8]]) -> Xof {
    cshake256(&[b"shifted-keys/", tag.as_bytes()].concat(), m)
}
