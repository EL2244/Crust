//! Plain FIPS 202 and FIPS 204 pieces, and the two unmodified ML-DSA verifiers. Not constant time.
use std::array::from_fn;
use std::sync::OnceLock;
pub const Q: i32 = 8380417;
pub const G1: i32 = 1 << 19;
pub const G2: i32 = (Q - 1) / 32;
pub type Po = [i32; 256];
pub type V = Vec<Po>;
#[derive(Clone, Copy, PartialEq)]
pub struct P {
    pub k: usize,
    pub l: usize,
    pub tau: usize,
    pub eta: i32,
    pub om: usize,
    pub cl: usize,
}
pub const P87: P = P { k: 8, l: 7, tau: 60, eta: 2, om: 75, cl: 64 };
pub const P65: P = P { k: 6, l: 5, tau: 49, eta: 4, om: 55, cl: 48 };
impl P {
    pub fn beta(&self) -> i32 {
        self.tau as i32 * self.eta
    }
    pub fn name(&self) -> usize {
        10 * self.k + self.l
    }
}
const RC: [u64; 24] = [
    1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080,
    0x80000001, 0x8000000080008008,
];
const RO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
macro_rules! each { ($i:ident, $e:expr) => { each!($i, $e, 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24) }; ($i:ident, $e:expr, $($n:literal)*) => { $({ const $i: usize = $n; $e; })* } }
fn f1600(a: &mut [u64; 25]) {
    for r in RC {
        let c: [u64; 5] = from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let mut b = [0; 25];
        each!(
            I,
            b[I / 5 + 5 * ((2 * (I % 5) + 3 * (I / 5)) % 5)] =
                (a[I] ^ c[(I + 4) % 5] ^ c[(I + 1) % 5].rotate_left(1)).rotate_left(RO[I])
        );
        each!(I, a[I] = b[I] ^ !b[I / 5 * 5 + (I + 1) % 5] & b[I / 5 * 5 + (I + 2) % 5]);
        a[0] ^= r;
    }
}
/// Keccak output stream.
pub struct X {
    a: [u64; 25],
    rate: usize,
    i: usize,
}
impl X {
    pub fn pad(rate: usize, m: &[&[u8]], dom: u8) -> X {
        let mut m = m.concat();
        m.push(dom);
        m.resize(m.len().div_ceil(rate) * rate, 0);
        *m.last_mut().unwrap() |= 128;
        let mut a = [0; 25];
        for b in m.chunks(rate) {
            for (i, w) in b.chunks(8).enumerate() {
                a[i] ^= u64::from_le_bytes(w.try_into().unwrap());
            }
            f1600(&mut a);
        }
        X { a, rate, i: 0 }
    }
    pub fn new(rate: usize, m: &[&[u8]]) -> X {
        X::pad(rate, m, 31)
    }
    pub fn byte(&mut self) -> u8 {
        if self.i == self.rate {
            f1600(&mut self.a);
            self.i = 0;
        }
        let b = (self.a[self.i / 8] >> (8 * (self.i % 8))) as u8;
        self.i += 1;
        b
    }
    pub fn n(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.byte()).collect()
    }
    /// Uniform in [0, m), by rejection.
    pub fn below(&mut self, m: u32) -> u32 {
        let k = 32 - (m - 1).leading_zeros();
        loop {
            let v =
                (0..k.div_ceil(8)).fold(0u32, |s, j| s | (self.byte() as u32) << (8 * j)) & ((1u64 << k) - 1) as u32;
            if v < m {
                return v;
            }
        }
    }
}
pub fn h(m: &[&[u8]], n: usize) -> Vec<u8> {
    X::new(136, m).n(n)
}
pub fn md(x: i32) -> i32 {
    x.rem_euclid(Q)
}
pub fn cen(x: i32) -> i32 {
    let x = md(x);
    if x > Q / 2 { x - Q } else { x }
}
pub fn pw(mut b: i64, mut e: u32) -> i64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q as i64;
        }
        b = b * b % Q as i64;
        e >>= 1;
    }
    r
}
fn mul(a: i32, b: i32) -> i32 {
    (a as u64 * b as u64 % Q as u64) as i32
}
fn red(a: i32) -> i32 {
    if a >= Q { a - Q } else { a }
}
fn zeta() -> &'static Po {
    static Z: OnceLock<Po> = OnceLock::new();
    Z.get_or_init(|| from_fn(|i| pw(1753, (i as u8).reverse_bits() as u32) as i32))
}
pub fn ntt(x: &Po) -> Po {
    let (z, mut w, mut m, mut n) = (zeta(), x.map(md), 0, 128);
    while n > 0 {
        for s in (0..256).step_by(2 * n) {
            m += 1;
            for j in s..s + n {
                let t = mul(z[m], w[j + n]);
                w[j + n] = red(w[j] + Q - t);
                w[j] = red(w[j] + t);
            }
        }
        n /= 2;
    }
    w
}
/// Inverse transform of reduced values, centred output.
fn intt(mut w: Po) -> Po {
    let (z, mut m, mut n) = (zeta(), 256, 1);
    while n < 256 {
        for s in (0..256).step_by(2 * n) {
            m -= 1;
            for j in s..s + n {
                let (t, u) = (w[j], w[j + n]);
                w[j] = red(t + u);
                w[j + n] = mul(u + Q - t, z[m]);
            }
        }
        n *= 2;
    }
    w.map(|v| cen(mul(v, 8347681)))
}
pub fn nttv(x: &V) -> V {
    x.iter().map(ntt).collect()
}
pub fn map(x: &V, f: impl Fn(i32) -> i32) -> V {
    x.iter().map(|p| p.map(&f)).collect()
}
pub fn zip(x: &V, y: &V, f: impl Fn(i32, i32) -> i32) -> V {
    x.iter().zip(y).map(|(p, q)| from_fn(|i| f(p[i], q[i]))).collect()
}
pub fn add(x: &V, y: &V) -> V {
    zip(x, y, |a, b| cen(a + b))
}
pub fn sub(x: &V, y: &V) -> V {
    zip(x, y, |a, b| cen(a - b))
}
pub fn inf(x: &V) -> i32 {
    x.iter().flatten().map(|&v| cen(v).abs()).max().unwrap()
}
/// Matrix times vector and scalar times vector: transformed inputs, centred coefficients out.
pub fn mv(a: &[V], x: &V) -> V {
    a.iter()
        .map(|r| {
            intt(from_fn(|i| (r.iter().zip(x).map(|(p, q)| p[i] as u64 * q[i] as u64).sum::<u64>() % Q as u64) as i32))
        })
        .collect()
}
pub fn sc(c: &Po, x: &V) -> V {
    x.iter().map(|p| intt(from_fn(|i| mul(c[i], p[i])))).collect()
}
pub fn p2r(x: i32) -> (i32, i32) {
    let x = md(x);
    let t = (x + 4095) >> 13;
    (t, x - (t << 13))
}
pub fn dec(x: i32) -> (i32, i32) {
    let x = md(x);
    let mut r = x % (2 * G2);
    if r > G2 {
        r -= 2 * G2;
    }
    if x - r == Q - 1 { (0, r - 1) } else { ((x - r) / (2 * G2), r) }
}
pub fn hi(x: &V) -> V {
    map(x, |v| dec(v).0)
}
pub fn lo(x: &V) -> V {
    map(x, |v| dec(v).1)
}
pub fn pack(x: &V, n: u32, f: impl Fn(i32) -> i32) -> Vec<u8> {
    let (mut o, mut a, mut k) = (vec![], 0u64, 0);
    for &v in x.iter().flatten() {
        a |= (f(v) as u64) << k;
        k += n;
        while k >= 8 {
            o.push(a as u8);
            a >>= 8;
            k -= 8;
        }
    }
    o
}
pub fn unpack(b: &[u8], n: u32, f: impl Fn(i32) -> i32) -> V {
    b.chunks(32 * n as usize)
        .map(|c| {
            let (mut a, mut k, mut it) = (0u64, 0, c.iter());
            from_fn(|_| {
                while k < n {
                    a |= (*it.next().unwrap() as u64) << k;
                    k += 8;
                }
                let v = a & ((1 << n) - 1);
                a >>= n;
                k -= n;
                f(v as i32)
            })
        })
        .collect()
}
pub fn expand_a(p: P, rho: &[u8]) -> Vec<V> {
    (0..p.k)
        .map(|i| {
            (0..p.l)
                .map(|j| {
                    let mut x = X::new(168, &[rho, &[j as u8, i as u8]]);
                    from_fn(|_| x.below(Q as u32) as i32)
                })
                .collect()
        })
        .collect()
}
pub fn expand_s(p: P, seed: &[u8]) -> (V, V) {
    let eta = p.eta;
    let mut s: V = (0..p.l + p.k)
        .map(|r| {
            let mut x = X::new(136, &[seed, &[r as u8, 0]]);
            let mut it = std::iter::repeat_with(move || x.byte() as i32)
                .flat_map(|b| [b & 15, b >> 4])
                .filter(|&b| b < if eta == 2 { 15 } else { 9 });
            from_fn(|_| {
                let b = it.next().unwrap();
                if eta == 2 { 2 - b % 5 } else { 4 - b }
            })
        })
        .collect();
    let s2 = s.split_off(p.l);
    (s, s2)
}
pub fn expand_mask(p: P, seed: &[u8], n: usize) -> V {
    (0..p.l).map(|j| unpack(&h(&[seed, &((n + j) as u16).to_le_bytes()], 640), 20, |x| G1 - x)[0]).collect()
}
pub fn ball(p: P, ct: &[u8]) -> Po {
    let mut x = X::new(136, &[ct]);
    let (s, mut c) = (x.n(8), [0; 256]);
    for i in 256 - p.tau..256 {
        let j = loop {
            let j = x.byte() as usize;
            if j <= i {
                break j;
            }
        };
        let t = i + p.tau - 256;
        c[i] = c[j];
        c[j] = 1 - 2 * (s[t / 8] as i32 >> (t % 8) & 1);
    }
    c
}
pub fn enc_sig(p: P, ct: &[u8], z: &V, hint: &V) -> Vec<u8> {
    let (mut y, mut n) = (vec![0; p.om + p.k], 0);
    for i in 0..p.k {
        for j in 0..256 {
            if hint[i][j] == 1 {
                y[n] = j as u8;
                n += 1;
            }
        }
        y[p.om + i] = n as u8;
    }
    [ct, &pack(z, 20, |x| G1 - x), &y].concat()
}
pub fn dec_sig(p: P, s: &[u8]) -> (&[u8], V) {
    (&s[..p.cl], unpack(&s[p.cl..p.cl + 640 * p.l], 20, |x| G1 - x))
}
pub fn enc_sk(p: P, rho: &[u8], k: &[u8], tr: &[u8], s1: &V, s2: &V, t0: &V) -> Vec<u8> {
    let n = if p.eta == 2 { 3 } else { 4 };
    [rho, k, tr, &pack(s1, n, |x| p.eta - x), &pack(s2, n, |x| p.eta - x), &pack(t0, 13, |x| 4096 - x)].concat()
}
macro_rules! by {
    ($p:expr, $m:ident, $t:ident, $e:expr) => {
        if $p == P65 {
            use fips204::ml_dsa_65 as $m;
            #[allow(unused)]
            type $t = ml_dsa::MlDsa65;
            $e
        } else {
            use fips204::ml_dsa_87 as $m;
            #[allow(unused)]
            type $t = ml_dsa::MlDsa87;
            $e
        }
    };
}
/// The unmodified signer.
pub fn stock_sign(p: P, sk: &[u8], m: &[u8], rnd: &[u8; 32]) -> Vec<u8> {
    use fips204::traits::*;
    by!(
        p,
        d,
        T,
        d::PrivateKey::try_from_bytes(sk.try_into().unwrap())
            .unwrap()
            .try_sign_with_seed(rnd, m, &[])
            .unwrap()
            .to_vec()
    )
}
/// The verdict of unmodified verifier 0 or 1.
pub fn verify(p: P, j: usize, pk: &[u8], m: &[u8], s: &[u8]) -> bool {
    use fips204::traits::*;
    by!(
        p,
        d,
        T,
        if j == 0 {
            d::PublicKey::try_from_bytes(pk.try_into().unwrap()).unwrap().verify(m, s.try_into().unwrap(), &[])
        } else {
            ml_dsa::Signature::<T>::decode(s.try_into().unwrap()).is_some_and(|g| {
                ml_dsa::VerifyingKey::<T>::decode(pk.try_into().unwrap()).verify_with_context(m, &[], &g)
            })
        }
    )
}
/// The common verdict of the two unmodified verifiers.
pub fn both(p: P, pk: &[u8], m: &[u8], s: &[u8]) -> bool {
    let a = verify(p, 0, pk, m, s);
    assert!(a == verify(p, 1, pk, m, s));
    a
}
