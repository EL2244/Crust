//! Binary tower fields and their arithmetic: bytes B=GF(2^8) with the AES polynomial, cells
//! F=B[z]/(z^2+z+lam), words K=GF(2)[x]/(x^64+x^4+x^3+x+1) with B and F embedded, and the
//! challenge field L=K[y]/(y^2+xy+1). Also additive FFTs over F and K, and amounts in the exponent.
use std::{arch::x86_64::*, mem::transmute as tm, ops::*, sync::OnceLock};

/// A 128-bit vector register, holding one element of L.
type X = __m128i;
/// A 512-bit vector register: four elements of L, eight words, or 32 cells.
pub type V = __m512i;
/// An element a0 + a1*y of L, with words a0, a1 of K.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C, align(16))]
pub struct L(pub u64, pub u64);
/// Four elements of L in one vector, on which the field operations act lane by lane.
#[derive(Clone, Copy)]
pub struct L4(pub V);
/// Zero and one of L.
pub const Z: L = L(0, 0);
pub const ONE: L = L(1, 0);
/// A word of K as an element of L.
#[inline(always)]
pub fn k(a: u64) -> L {
    L(a, 0)
}

/// Defines, for $T (L or L4), the accumulator $A of unreduced carry-less products, and addition,
/// multiplication, multiplication by a word (mk) and squaring on $T.
macro_rules! fld {
    ($T:ty,$A:ident,$M:ty,$cl:ident,$ul:ident,$uh:ident,$sl:ident,$sr:ident,$bs:ident,$x:ident,$t3:ident) => {
        #[derive(Clone, Copy)]
        #[repr(C)]
        pub struct $A($M, $M, $M);
        impl Default for $A {
            #[inline(always)]
            fn default() -> Self {
                unsafe { std::mem::zeroed() }
            }
        }
        impl $A {
            // mac: adds the unreduced product a*b, as its three parts a0b0, a0b1+a1b0 and a1b1.
            #[inline(always)]
            pub fn mac(&mut self, a: $T, b: $T) {
                unsafe {
                    let (a, b): ($M, $M) = (tm(a), tm(b));
                    self.0 = $x(self.0, $cl(a, b, 0));
                    self.2 = $x(self.2, $cl(a, b, 17));
                    self.1 = $t3(self.1, $cl(a, b, 1), $cl(a, b, 16), 0x96)
                }
            }
            // mk: adds the unreduced product of a with the low word b0 of b, a word of K.
            #[inline(always)]
            pub fn mk(&mut self, a: $T, b: $T) {
                unsafe {
                    let (a, b): ($M, $M) = (tm(a), tm(b));
                    self.0 = $x(self.0, $cl(a, b, 0));
                    self.1 = $x(self.1, $cl(a, b, 1))
                }
            }
            // r2: reduces two 128-bit products modulo the polynomial of K; a gives the low word, b the high.
            #[inline(always)]
            unsafe fn r2(a: $M, b: $M) -> $T {
                let (l, h) = ($ul(a, b), $uh(a, b));
                let h = $x($t3(h, $sr(h, 63), $sr(h, 61), 0x96), $sr(h, 60));
                tm($t3($t3(l, h, $sl(h, 1), 0x96), $sl(h, 3), $sl(h, 4), 0x96))
            }
            // red: replaces y^2 by xy+1 and reduces, giving the accumulated sum as an element of L.
            #[inline(always)]
            pub fn red(&self) -> $T {
                unsafe {
                    Self::r2($x(self.0, self.2), $t3(self.1, $sl(self.2, 1), $bs($sr(self.2, 63), 8), 0x96))
                }
            }
        }
        impl Add for $T {
            type Output = $T;
            #[inline(always)]
            fn add(self, o: $T) -> $T {
                unsafe { tm($x(tm(self), tm(o))) }
            }
        }
        impl AddAssign for $T {
            #[inline(always)]
            fn add_assign(&mut self, o: $T) {
                *self = *self + o
            }
        }
        impl Mul for $T {
            type Output = $T;
            #[inline(always)]
            fn mul(self, o: $T) -> $T {
                let mut a = $A::default();
                a.mac(self, o);
                a.red()
            }
        }
        impl $T {
            // mk: product with the low word of b, a word of K; the high word of b is ignored.
            #[inline(always)]
            pub fn mk(self, b: $T) -> $T {
                unsafe {
                    let (a, b): ($M, $M) = (tm(self), tm(b));
                    $A::r2($cl(a, b, 0), $cl(a, b, 1))
                }
            }
            // sq: the square a0^2 + a1^2 y^2, since the cross term vanishes in characteristic 2.
            #[inline(always)]
            pub fn sq(self) -> $T {
                unsafe {
                    let a: $M = tm(self);
                    $A($cl(a, a, 0), std::mem::zeroed(), $cl(a, a, 17)).red()
                }
            }
        }
    };
}
// Arithmetic on one element of L, with 128-bit carry-less multiplication.
fld!(
    L,
    Acc,
    X,
    _mm_clmulepi64_si128,
    _mm_unpacklo_epi64,
    _mm_unpackhi_epi64,
    _mm_slli_epi64,
    _mm_srli_epi64,
    _mm_bslli_si128,
    _mm_xor_si128,
    _mm_ternarylogic_epi64
);
// The same on four lanes of L at once, with 512-bit carry-less multiplication.
fld!(
    L4,
    Acc4,
    V,
    _mm512_clmulepi64_epi128,
    _mm512_unpacklo_epi64,
    _mm512_unpackhi_epi64,
    _mm512_slli_epi64,
    _mm512_srli_epi64,
    _mm512_bslli_epi128,
    _mm512_xor_si512,
    _mm512_ternarylogic_epi64
);
impl Mul<u64> for L {
    type Output = L;
    /// Multiplies by a word of K.
    #[inline(always)]
    fn mul(self, o: u64) -> L {
        self.mk(k(o))
    }
}

impl Acc {
    /// Accumulates a times the word b of K.
    #[inline(always)]
    pub fn mack(&mut self, a: L, b: u64) {
        self.mk(a, k(b))
    }
}

/// Copies one element of L into all four lanes.
#[inline(always)]
pub fn bc(a: L) -> L4 {
    unsafe { L4(_mm512_broadcast_i32x4(tm(a))) }
}

/// Copies one word of K, as an element of L, into all four lanes.
#[inline(always)]
pub fn bk(a: u64) -> L4 {
    bc(k(a))
}

/// Packs four elements of L into lanes.
#[inline(always)]
pub fn l4(a: [L; 4]) -> L4 {
    unsafe { tm(a) }
}

/// Unpacks the four lanes.
#[inline(always)]
pub fn un(a: L4) -> [L; 4] {
    unsafe { tm(a) }
}

/// Product in K.
#[inline(always)]
pub fn km(a: u64, b: u64) -> u64 {
    (k(a) * b).0
}

/// The power a^e in K, by square and multiply.
pub fn kp(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = km(r, a)
        }
        a = km(a, a);
        e >>= 1
    }
    r
}

/// Inverse in K, computed as a^(2^64-2), so that 0 maps to 0.
pub fn ki(a: u64) -> u64 {
    kp(a, !1)
}

/// The encoding gamma^v of an amount v, with gamma the word x, whose order 2^64-1 tb() checks;
/// v may be negative and is reduced modulo 2^64-1.
pub fn gp(v: i128) -> u64 {
    kp(2, v.rem_euclid(u64::MAX as i128) as u64)
}

impl L {
    /// Inverse in L, through the conjugate a0 + a1(y+x) and the norm in K; 0 maps to 0.
    pub fn inv(self) -> L {
        let c = self.0 ^ km(2, self.1);
        L(c, self.1) * ki(km(self.0, c) ^ km(self.1, self.1))
    }
}

/// Inner product over L of the first min(len) entries.
pub fn dot(a: &[L], b: &[L]) -> L {
    let n = a.len().min(b.len());
    let (mut s, mut t) = (Acc4::default(), Acc::default());
    unsafe {
        for i in (0..n & !3).step_by(4) {
            s.mac(
                L4(_mm512_loadu_si512(a.as_ptr().add(i) as _)),
                L4(_mm512_loadu_si512(b.as_ptr().add(i) as _)),
            )
        }
    }
    for i in n & !3..n {
        t.mac(a[i], b[i])
    }
    let s = un(s.red());
    s[0] + s[1] + s[2] + s[3] + t.red()
}

/// Inner product of elements of L with words of K.
pub fn dotk(a: &[L], b: &[u64]) -> L {
    let mut s = Acc::default();
    for (x, y) in a.iter().zip(b) {
        s.mack(*x, *y)
    }
    s.red()
}

/// Evaluates at x, by Horner's rule, the polynomial whose coefficients c start with the constant.
pub fn hor(c: &[L], x: L) -> L {
    c.iter().rev().fold(Z, |r, a| r * x + *a)
}

/// Lagrange basis of the points p at x
pub fn lagp(p: &[u64], x: L) -> Vec<L> {
    let n = p.len();
    let mut o = vec![ONE; n];
    for i in 1..n {
        o[i] = o[i - 1] * (x + k(p[i - 1]))
    }
    let mut s = ONE;
    for i in (0..n).rev() {
        let d = (0..n).fold(1, |d, j| if j == i { d } else { km(d, p[i] ^ p[j]) });
        o[i] = o[i] * s * ki(d);
        s = s * (x + k(p[i]))
    }
    o
}

/// Lagrange basis at x on the n points o..o+n, each integer read as a word of K.
pub fn lag(o: u64, n: u64, x: L) -> Vec<L> {
    lagp(&(o..o + n).collect::<Vec<_>>(), x)
}

/// Lagrange basis at x on the n points emb(0),...,emb(n-1), the first n cells embedded in K.
pub fn lagf(n: usize, x: L) -> Vec<L> {
    lagp(&(0..n as u16).map(emb).collect::<Vec<_>>(), x)
}

/// The table s*eq(r,h) over all bit strings h, where bit b of the index h pairs with r[b].
pub fn eqv(r: &[L], s: L) -> Vec<L> {
    let mut t = vec![Z; 1 << r.len()];
    t[0] = s;
    for (b, x) in r.iter().enumerate() {
        for i in 0..1 << b {
            let h = t[i] * *x;
            t[i + (1 << b)] = h;
            t[i] += h
        }
    }
    t
}

/// eq(a,b), the product of 1+a_i+b_i, which in characteristic 2 is the multilinear eq.
pub fn eq(a: &[L], b: &[L]) -> L {
    a.iter().zip(b).fold(ONE, |r, (x, y)| r * (ONE + *x + *y))
}

/// Halves a table by fixing its lowest variable at r: pairs (c0,c1) become c0 + r(c0+c1).
pub fn fold(v: &[L], r: L) -> Vec<L> {
    v.chunks(2).map(|c| c[0] + r * (c[1] + c[0])).collect()
}

/// The multilinear extension of the table v at the point e, whose first coordinate is the lowest bit.
pub fn mle(v: &[L], e: &[L]) -> L {
    let h = e.len() / 2;
    let lo = eqv(&e[..h], ONE);
    let t: Vec<L> = v.chunks(1 << h).map(|c| dot(c, &lo)).collect();
    dot(&t, &eqv(&e[h..], ONE))
}

/// The raw bytes of a slice.
pub fn bytes<T: Copy>(v: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

/// A CPU-time reading, in seconds.
#[derive(Clone, Copy)]
pub struct Instant(f64);
extern "C" {
    fn clock_gettime(c: i32, t: *mut [i64; 2]) -> i32;
}

impl Instant {
    /// Reads clock c (2: the process's CPU time, 3: the calling thread's) in seconds.
    fn c(c: i32) -> f64 {
        let mut t = [0; 2];
        unsafe {
            clock_gettime(c, &mut t);
        }
        t[0] as f64 + t[1] as f64 * 1e-9
    }

    /// The process's CPU time now.
    pub fn now() -> Instant {
        Instant(Self::c(2))
    }

    /// The calling thread's CPU time now, in seconds.
    pub fn th() -> f64 {
        Self::c(3)
    }

    /// The process's CPU time since self.
    pub fn elapsed(&self) -> Instant {
        Instant(Self::c(2) - self.0)
    }

    /// The stored number of seconds.
    pub fn as_secs_f64(&self) -> f64 {
        self.0
    }

    /// The process's CPU time since self, in seconds.
    pub fn s(&self) -> f64 {
        Self::c(2) - self.0
    }
}

/// Product in B, with the AES polynomial x^8+x^4+x^3+x+1.
pub fn bm(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0;
    while b > 0 {
        if b & 1 == 1 {
            r ^= a
        }
        a = a << 1 ^ if a >> 7 == 1 { 0x1b } else { 0 };
        b >>= 1
    }
    r
}

/// Tables for cells and words, built once by tb().
pub struct Tables {
    /// The constant lam, for which z^2+z+lam has no root in B, so that F=B[z]/(z^2+z+lam).
    lam: u8,
    /// Powers of a generator of the nonzero cells, stored twice so that a sum of two logs indexes it.
    ex: Vec<u16>,
    /// Discrete logs of the nonzero cells.
    lg: Vec<u16>,
    /// Byte tables of the map from four cells, packed in 64 bits, to the word c0+c1x+c2x^2+c3x^3 of K.
    fr: Vec<[u64; 256]>,
    /// Byte tables of the inverse map, from a word to its four cells.
    to: Vec<[u64; 256]>,
    /// FFT data for F embedded in K, on whose points the rows are encoded.
    pub fd: Domain,
    /// Twiddle factors, as cells, of the FFT over F by Tables::fft.
    tw: Vec<Vec<u16>>,
    /// FFT data for the span of 1, x, ..., x^29 in K, the domains of the commitments in Sigma.
    pub kd: Domain,
}

/// For each group of eight basis words, the table of all 256 sums of a subset of them.
fn lin(b: &[u64]) -> Vec<[u64; 256]> {
    b.chunks(8)
        .map(|c| std::array::from_fn(|x| (0..8).fold(0, |r, j| if x >> j & 1 == 1 { r ^ c[j] } else { r })))
        .collect()
}

/// The tables, built on first use.
pub fn tb() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        // Check that x generates K^x, at every prime factor of 2^64-1.
        for q in [3, 5, 17, 257, 641, 65537, 6700417] {
            assert!(kp(2, !0 / q) != 1)
        }
        // Find lam; then f lists the powers of a generator of the subgroup of order 2^16-1, which is F^x.
        let lam = (1..=255u8).find(|&l| (0..=255u8).all(|x| bm(x, x) ^ x != l)).unwrap();
        let h = kp(2, !0 / 65535);
        let mut f = vec![1; 65535];
        for i in 1..65535 {
            f[i] = km(f[i - 1], h)
        }
        // Embed B by a root of the AES polynomial, and z by a root of z^2+z+lam.
        let be = *f.iter().find(|&&b| kp(b, 8) ^ kp(b, 4) ^ kp(b, 3) ^ b == 1).unwrap();
        let eb = lin(&(0..8).map(|i| kp(be, i)).collect::<Vec<_>>())[0];
        let ze = *f.iter().find(|&&z| km(z, z) ^ z == eb[lam as usize]).unwrap();
        // a: bit i&15 of cell i>>4 maps to its embedding times x^(i>>4).
        let mut a: Vec<u64> = (0..64)
            .map(|i| km(km(eb[1 << (i & 7)], if i & 8 > 0 { ze } else { 1 }), 1 << (i >> 4)))
            .collect();
        let (fr, fd) = (lin(&a), Domain::new(&a[..16]));
        // Invert that map by Gaussian elimination over GF(2).
        let mut b: Vec<u64> = (0..64).map(|i| 1 << i).collect();
        for c in 0..64 {
            let p = (c..64).find(|&p| a[p] >> c & 1 == 1).unwrap();
            a.swap(p, c);
            b.swap(p, c);
            for i in 0..64 {
                if i != c && a[i] >> c & 1 == 1 {
                    a[i] ^= a[c];
                    b[i] ^= b[c]
                }
            }
        }
        let to = lin(&b);
        // Exponential and log tables of F^x, in cell form.
        let (mut ex, mut lg) = (vec![0; 131070], vec![0; 65536]);
        for i in 0..65535 {
            let v = ap(&to, f[i]) as u16;
            ex[i] = v;
            ex[i + 65535] = v;
            lg[v as usize] = i as u16
        }
        // Twiddle factors for each level of the FFT over F.
        let tw = (0..11)
            .map(|i| (0..32768 >> i).map(|x| ap(&to, fd.at(i, x << i + 1)) as u16).collect())
            .collect();
        Tables { lam, ex, lg, fr, to, fd, tw, kd: Domain::new(&(0..30).map(|i| 1 << i).collect::<Vec<_>>()) }
    })
}

/// Applies the linear map given by eight byte tables to a 64-bit string.
#[inline(always)]
fn ap(t: &[[u64; 256]], x: u64) -> u64 {
    (0..8).fold(0, |r, i| r ^ t[i][(x >> 8 * i & 255) as usize])
}

impl Tables {
    /// Product in F.
    #[inline(always)]
    pub fn m(&self, a: u16, b: u16) -> u16 {
        if a == 0 || b == 0 {
            0
        } else {
            self.ex[self.lg[a as usize] as usize + self.lg[b as usize] as usize]
        }
    }

    /// Inverse in F with 0 mapped to 0, as in a V-gate.
    pub fn i(&self, a: u16) -> u16 {
        if a == 0 {
            0
        } else {
            self.ex[65535 - self.lg[a as usize] as usize]
        }
    }

    /// The embedding of a cell into K.
    #[inline(always)]
    pub fn e(&self, a: u16) -> u64 {
        self.fr[0][a as usize & 255] ^ self.fr[1][a as usize >> 8]
    }

    /// constant pair for 32-lane multiplication by w in F
    #[inline(always)]
    pub fn c(&self, w: u16) -> (V, V) {
        unsafe {
            (
                _mm512_set1_epi16((w ^ w << 8) as i16),
                _mm512_gf2p8mul_epi8(
                    _mm512_set1_epi8((w >> 8) as i8),
                    _mm512_set1_epi16(256 | self.lam as i16),
                ),
            )
        }
    }

    /// Additive FFT over F, in place: 2^11 coefficients per lane, 32 cells per vector, evaluated on the
    /// 2^11 points of fd whose indices start at o.
    pub fn fft(&self, a: &mut [V], o: usize) {
        for i in (0..11).rev() {
            for (j, b) in a.chunks_exact_mut(2 << i).enumerate() {
                let c = self.c(self.tw[i][(o >> i + 1) + j]);
                let (x, y) = b.split_at_mut(1 << i);
                for (x, y) in x.iter_mut().zip(y) {
                    *x = vm(*x, *y, c);
                    *y = (L4(*x) + L4(*y)).0
                }
            }
        }
    }
}

/// s + a*c on 32 lanes of F
#[inline(always)]
pub fn vm(s: V, a: V, c: (V, V)) -> V {
    unsafe {
        _mm512_ternarylogic_epi64(
            s,
            _mm512_gf2p8mul_epi8(a, c.0),
            _mm512_gf2p8mul_epi8(_mm512_shldi_epi16(a, a, 8), c.1),
            0x96,
        )
    }
}

/// The embedding of a cell into K.
pub fn emb(a: u16) -> u64 {
    tb().e(a)
}

/// The word held in four cells, c0+c1x+c2x^2+c3x^3.
pub fn wc(c: &[u16]) -> u64 {
    ap(&tb().fr, c[0] as u64 | (c[1] as u64) << 16 | (c[2] as u64) << 32 | (c[3] as u64) << 48)
}

/// The four cells that hold a word.
pub fn toc(a: u64) -> [u16; 4] {
    unsafe { tm(ap(&tb().to, a)) }
}

/// The element of L held in eight cells: four for a0, four for a1.
pub fn wl(c: &[u16]) -> L {
    L(wc(c), wc(&c[4..]))
}

/// Basis element b_i of K over B, for i < 8: z^(i%2) x^(i/2) with z embedded.
pub fn bb(i: usize) -> u64 {
    tb().fr[i][1]
}

/// The map wd of the page: packs cells in blocks of eight into words, sum_j c_j b_j with b_j = bb(j).
/// It is F-linear, and a bijection on bytes.
pub fn wb(c: &[u16]) -> Vec<u64> {
    c.chunks(8).map(|c| c.iter().enumerate().fold(0, |r, (i, x)| r ^ km(bb(i), emb(*x)))).collect()
}

/// FFT data for a subspace of K with basis b: row i holds the subspace polynomial of the first i
/// basis points, normalized to 1 at point i, evaluated at every basis point (row 0 is b / b_0).
pub struct Domain(Vec<Vec<u64>>);
impl Domain {
    /// Builds the rows from the basis b.
    pub fn new(b: &[u64]) -> Domain {
        let mut w = vec![b.to_vec()];
        for i in 0..b.len() {
            let n = ki(w[i][i]);
            w[i].iter_mut().for_each(|x| *x = km(*x, n));
            w.push(w[i].iter().map(|&x| km(x, x ^ 1)).collect())
        }
        Domain(w)
    }

    #[inline]
    /// The normalized subspace polynomial of row i at the point whose index bits x select basis points.
    pub fn at(&self, i: usize, mut x: usize) -> u64 {
        let mut r = 0;
        while x > 0 {
            r ^= self.0[i][x.trailing_zeros() as usize];
            x &= x - 1
        }
        r
    }

    /// The novel polynomial basis X_0..X_(2^n-1) at the point of index x, where X_j is the product
    /// of at(i, x) over the set bits i of j.
    pub fn basis(&self, n: usize, x: usize) -> Vec<u64> {
        let mut t = vec![1; 1 << n];
        for i in 0..n {
            let w = self.at(i, x);
            for j in 0..1 << i {
                t[j + (1 << i)] = km(t[j], w)
            }
        }
        t
    }

    /// Additive FFT over K in place on 2^l coefficients, each a vector of eight words: evaluates them
    /// at the points of index o..o+2^l, or with inv interpolates those values back to coefficients.
    pub fn fft(&self, a: &mut [V], l: usize, o: usize, inv: bool) {
        if l == 0 {
            return;
        }
        let w = bk(self.at(l - 1, o));
        let h = a.len() / 2;
        let (x, y) = a.split_at_mut(h);
        if inv {
            self.fft(x, l - 1, o, inv);
            self.fft(y, l - 1, o + (1 << l - 1), inv);
            for (x, y) in x.iter_mut().zip(y) {
                *y = (L4(*x) + L4(*y)).0;
                *x = (L4(*x) + L4(*y).mk(w)).0
            }
        } else {
            for (x, y) in x.iter_mut().zip(y.iter_mut()) {
                *x = (L4(*x) + L4(*y).mk(w)).0;
                *y = (L4(*x) + L4(*y)).0
            }
            self.fft(x, l - 1, o, inv);
            self.fft(y, l - 1, o + (1 << l - 1), inv)
        }
    }
}

/// n zero vectors.
pub fn vz(n: usize) -> Vec<V> {
    vec![bc(Z).0; n]
}

/// The vectors viewed as words.
pub fn wds(v: &mut [V]) -> &mut [u64] {
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as _, v.len() * 8) }
}

/// The vectors viewed as cells.
pub fn hs(v: &mut [V]) -> &mut [u16] {
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as _, v.len() * 32) }
}

/// Recovers an amount from its encoding v = x^amount in GF(2^64); the encoding is not meant to hide it.
/// This is textbook Pohlig-Hellman with baby-step giant-step, since 2^64 - 1 has only small prime factors.
pub fn exponent(v: u64) -> Option<u64> {
    if v == 0 {
        return None;
    }
    let (mut r, n) = (0u128, u64::MAX as u128);
    for q in [3u64, 5, 17, 257, 641, 65537, 6700417] {
        let (g, mut h, m) = (kp(2, !0 / q), kp(v, !0 / q), q.isqrt() + 1);
        let mut t = std::collections::HashMap::new();
        let mut c = 1;
        for j in 0..m {
            t.insert(c, j);
            c = km(c, g)
        }
        let s = ki(c);
        let mut i = 0;
        let e = loop {
            if let Some(j) = t.get(&h) {
                break i * m + j;
            }
            h = km(h, s);
            i += 1
        };
        let (c, mut y, mut p) = (!0 / q, 1, q - 2);
        let mut b = c % q;
        while p > 0 {
            if p & 1 == 1 {
                y = y * b % q
            }
            b = b * b % q;
            p >>= 1
        }
        r = (r + (e % q * y % q) as u128 * c as u128) % n
    }
    Some(r as u64)
}
