//! The check ring GR(2^n, 256) = Z[x] / (2^n, x^256 + x^10 + x^5 + x^2 + 1) on words of 32 or 64 bits. Modulo 2 it is
//! K. A single product takes three levels of Karatsuba's rule, and long lists go eight at a time (eight).
pub(crate) mod eight;

use core::hint::black_box;
use seed_engine::k::K;
use seed_engine::small::Small;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// A word, with arithmetic modulo its size.
pub(crate) trait Word: Copy + Default + DefaultIsZeroes {
    fn of(x: u64) -> Self;
    fn wide(self) -> u64;
    fn add(self, b: Self) -> Self;
    fn sub(self, b: Self) -> Self;
    fn mul(self, b: Self) -> Self;
}

macro_rules! word {
    ($t:ty) => {
        impl Word for $t {
            #[inline(always)]
            fn of(x: u64) -> $t {
                x as $t
            }

            #[inline(always)]
            fn wide(self) -> u64 {
                self as u64
            }

            #[inline(always)]
            fn add(self, b: $t) -> $t {
                self.wrapping_add(b)
            }

            #[inline(always)]
            fn sub(self, b: $t) -> $t {
                self.wrapping_sub(b)
            }

            #[inline(always)]
            fn mul(self, b: $t) -> $t {
                self.wrapping_mul(b)
            }
        }
    };
}

word!(u32);
word!(u64);

/// 256 coefficients.
pub(crate) type Poly<W> = [W; 256];

pub(crate) fn zero<W: Word>() -> Poly<W> {
    [W::default(); 256]
}

pub(crate) fn plus<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].add(b[i]);
    }
    out
}

pub(crate) fn minus<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].sub(b[i]);
    }
    out
}

/// Adds s times a.
#[inline(always)]
pub(crate) fn add_scaled<W: Word>(to: &mut [W], a: &Poly<W>, s: W) {
    let to = &mut to[..256];
    for i in 0..256 {
        to[i] = to[i].add(a[i].mul(s));
    }
}

/// Adds x times y.
#[inline(always)]
fn add_times<W: Word, const N: usize>(run: &mut [W; N], x: W, y: &[W]) {
    for i in 0..N {
        run[i] = run[i].add(x.mul(y[i]));
    }
}

/// The element that a polynomial of 512 coefficients stands for. The top ten coefficients come round twice.
#[inline(never)]
pub(crate) fn reduce<W: Word>(wide: &[W; 512]) -> Poly<W> {
    let (mut high, mut out) = ([W::default(); 276], zero());
    high[10..266].copy_from_slice(&wide[256..]);
    for i in 0..10 {
        let over = high[264 + i].add(high[261 + i]).add(high[256 + i]);
        high[10 + i] = high[10 + i].sub(over);
    }
    for i in 0..256 {
        out[i] = wide[i].sub(high[10 + i].add(high[8 + i]).add(high[5 + i]).add(high[i]));
    }
    high.zeroize();
    out
}

/// A factor, cut into its 27 parts of 32 coefficients, each after eight zeros. The digits of a number name the low half,
/// the high half or their sum, from the first cut on.
#[derive(Clone, Copy)]
pub(crate) struct Spread<W>([W; 27 * 40 + 8]);

impl<W: Word> Default for Spread<W> {
    fn default() -> Spread<W> {
        Spread([W::default(); 27 * 40 + 8])
    }
}

impl<W: Word> DefaultIsZeroes for Spread<W> {}

/// The two halves of a run of 2 H entries and their sum, STEP apart.
#[inline(always)]
fn cut_run<W: Word, const H: usize, const STEP: usize>(x: &[W], y: &mut [W]) {
    y[..H].copy_from_slice(&x[..H]);
    y[STEP..STEP + H].copy_from_slice(&x[H..]);
    for i in 0..H {
        y[2 * STEP + i] = x[i].add(x[H + i]);
    }
}

/// The same for each run.
#[inline(always)]
fn cut<W: Word, const H: usize, const STEP: usize>(from: &[W], to: &mut [W]) {
    for r in 0..from.len() / (2 * H) {
        cut_run::<W, H, STEP>(&from[2 * H * r..2 * H * (r + 1)], &mut to[3 * STEP * r..3 * STEP * (r + 1)]);
    }
}

impl<W: Word> Spread<W> {
    pub fn set(&mut self, a: &Poly<W>) {
        let (mut one, mut two) = ([W::default(); 384], [W::default(); 576]);
        cut::<W, 128, 128>(a, &mut one);
        cut::<W, 64, 64>(&one, &mut two);
        cut::<W, 32, 40>(&two, &mut self.0[8..]);
    }

    pub fn of(a: &Poly<W>) -> Spread<W> {
        let mut out = Spread::default();
        out.set(a);
        out
    }
}

/// A sum of products, in 27 parts.
#[derive(Clone, Copy)]
pub(crate) struct Sum<W>([[W; 64]; 27]);

impl<W: Word> Default for Sum<W> {
    fn default() -> Sum<W> {
        Sum([[W::default(); 64]; 27])
    }
}

impl<W: Word> DefaultIsZeroes for Sum<W> {}

/// Eight coefficients of a, from place 8 q on, meet forty of the product. The counter passes black_box, so that the
/// compiler works on the forty side by side.
#[inline(always)]
fn add_eight<W: Word>(run: &mut [W; 40], a: &[W], b: &[W], q: usize) {
    for step in 0..8 {
        let i = black_box(step) % 8;
        add_times(run, a[8 * q + i], &b[8 - i..48 - i]);
    }
}

/// Adds a b for 32 coefficients each, where b stands between zeros.
#[inline(always)]
fn add_short<W: Word>(sum: &mut [W; 64], a: &[W], b: &[W]) {
    let (a, b) = (&a[..32], &b[..48]);
    for q in 0..4 {
        let mut run = [W::default(); 40];
        run.copy_from_slice(&sum[8 * q..8 * q + 40]);
        add_eight(&mut run, a, b, q);
        sum[8 * q..8 * q + 40].copy_from_slice(&run);
    }
}

/// The product of two runs of 2 H coefficients, from those of their halves and of the sums of these.
#[inline(always)]
fn join_run<W: Word, const H: usize>(x: &[W], y: &mut [W]) {
    y.copy_from_slice(&x[..4 * H]);
    for i in 0..2 * H {
        y[H + i] = y[H + i].add(x[4 * H + i].sub(x[i]).sub(x[2 * H + i]));
    }
}

/// The same for each pair of runs.
#[inline(always)]
fn join<W: Word, const H: usize>(from: &[W], to: &mut [W]) {
    for r in 0..from.len() / (6 * H) {
        join_run::<W, H>(&from[6 * H * r..6 * H * (r + 1)], &mut to[4 * H * r..4 * H * (r + 1)]);
    }
}

impl<W: Word> Sum<W> {
    /// Adds a b.
    #[inline(never)]
    pub fn add(&mut self, a: &Spread<W>, b: &Spread<W>) {
        for t in 0..27 {
            add_short(&mut self.0[t], &a.0[40 * t + 8..], &b.0[40 * t..]);
        }
    }

    /// The sum as a polynomial.
    pub fn wide(&self) -> [W; 512] {
        let (mut two, mut one, mut out) = ([W::default(); 1152], [W::default(); 768], [W::default(); 512]);
        join::<W, 32>(self.0.as_flattened(), &mut two);
        join::<W, 64>(&two, &mut one);
        join::<W, 128>(&one, &mut out);
        out
    }

    /// The sum in the ring.
    pub fn reduce(&self) -> Poly<W> {
        reduce(&self.wide())
    }
}

#[inline(never)]
pub(crate) fn times<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut sum = Sum::default();
    sum.add(&Spread::of(a), &Spread::of(b));
    sum.reduce()
}

/// The polynomial with the bits of an element of K.
fn lift<W: Word>(a: &K) -> Poly<W> {
    let mut out = zero();
    for i in 0..256 {
        out[i] = W::of((a.0[i / 64] >> (i % 64)) & 1);
    }
    out
}

/// A public element modulo 2.
pub(crate) fn low<W: Word>(a: &Poly<W>) -> K {
    let mut out = [0; 4];
    for i in 0..256 {
        out[i / 64] |= (a[i].wide() & 1) << (i % 64);
    }
    K(out)
}

/// The steps of Newton's rule that reach n bits from one.
fn steps(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}

/// h (2 - a h).
fn sharpen<W: Word>(a: &Poly<W>, h: &Poly<W>) -> Poly<W> {
    let mut rest = minus(&zero(), &times(a, h));
    rest[0] = rest[0].add(W::of(2));
    times(h, &rest)
}

/// 1 / a modulo 2^n, for a public unit.
pub(crate) fn inverse<W: Word>(a: &Poly<W>, n: usize) -> Poly<W> {
    let mut out = lift(&low(a).inverse());
    for _ in 0..steps(n) {
        out = sharpen(a, &out);
    }
    out
}

/// The modulus of E and its derivative at z, by Horner's rule.
fn modulus<W: Word>(e: Small, z: &Poly<W>) -> (Poly<W>, Poly<W>) {
    let (mut value, mut slope) = (*z, zero::<W>());
    value[0] = value[0].add(W::of((e.low as u64 >> (e.m - 1)) & 1));
    slope[0] = W::of(1);
    for i in 1..e.m {
        slope = plus(&times(&slope, z), &value);
        value = times(&value, z);
        value[0] = value[0].add(W::of((e.low as u64 >> (e.m - 1 - i)) & 1));
    }
    (value, slope)
}

/// The images of 1, z, ..., z^7 modulo 2^n: the powers of the root of the modulus of E that lies over K::powers.
pub(crate) fn powers<W: Word>(e: Small, n: usize) -> Vec<Poly<W>> {
    let mut z = lift(&K::powers(e)[1]);
    let mut h = lift(&low(&modulus(e, &z).1).inverse());
    for _ in 0..steps(n) {
        let (value, slope) = modulus(e, &z);
        h = sharpen(&slope, &h);
        z = minus(&z, &times(&value, &h));
    }
    let mut out = vec![zero::<W>(); e.m];
    out[0][0] = W::of(1);
    for c in 1..e.m {
        out[c] = times(&out[c - 1], &z);
    }
    out
}

/// The polynomial of x over the ring of points: x^32 is the sum of MINIMAL[i] x^i, modulo 2^64.
#[rustfmt::skip]
pub(crate) const MINIMAL: [[u64; 8]; 32] = [
    [0x481939d97d7e9576, 0x97e2cd1a87183489, 0x939efabfc27a3144, 0x0293ed86a3d2fec1, 0x4514c879808088db, 0x99ec24d43d7ebab6, 0xb4cfca01f62545f3, 0x35d34cf9815c494b],
    [0x16e4a0005e7de3a9, 0x7d61907e95310b83, 0x99f83db952d04de8, 0xf7ad671c226f5566, 0xd16746b6d385a4ce, 0x933433717d65c66b, 0x33b9de54e6bb16e0, 0x3bb2c1b99386b5ba],
    [0x5a17b7ac806d055e, 0x25ef5aee70e57e9e, 0xbae7af15f3e5b0b0, 0x6cab1411f3fdfc36, 0x8651f43631af0c61, 0x302ab5c2ec2a7542, 0x0855c42bef09712c, 0x11087dd2abb94b52],
    [0x58a353e99e98e7f7, 0xa0070c76668696ee, 0x2e6356f5c79f60e7, 0x79e93f523171ca6a, 0x49aa7e5b23192b70, 0x9a38f315f63798eb, 0x940e60a15993794f, 0x152636ac7fd77e94],
    [0x83491cc5409d46c1, 0x2a615587ab1c8de6, 0x66518e37f7b4cfa3, 0x11766885f0c2e72d, 0x22c48326bc017d4a, 0xbb21e17f86f389a7, 0x012a72e370e8831f, 0x03a33f0894e31b8c],
    [0xfbe74235a2fe648f, 0xcea1accaffaf4484, 0x33f346fa8e2dbe17, 0xcde8a41e736990d6, 0x5aee2cb3ef113345, 0x8c26b0221403ee22, 0xef7c92d31cd9c963, 0xcbd640a57d462a54],
    [0xaa51f1be38c2fde8, 0xa32abe5173337cce, 0xb790783067ff0033, 0x8f36a447c774ab7f, 0x88afe9a4e6cdeafb, 0xca841e2b080e0093, 0x1e84ea919895ab97, 0x82a836ab2e05f975],
    [0xf0912c0843bfe788, 0x9d3340bc4d51c113, 0xffec11fb1200b18a, 0x30adac5671edaaaf, 0x5ee76fd2a3ddda91, 0x2d3e2aecd0a0e265, 0x3a79de80e5372813, 0x986008ec0ab4d7ac],
    [0x35f7cfd793860b63, 0xd9697a0bf3d44f25, 0x4df57c2b99bcf292, 0xdeb48033edbe2352, 0x89f05a0c8c6a31f0, 0x6f33db344b0bc3ea, 0x0c725653f2f0c559, 0xdcd39254a5fe771b],
    [0xc437cf93eac3c0db, 0xcfbabc606aa1e8aa, 0xf99073a7a17442f1, 0xfe76905a390d6b3c, 0xf8b89b1d0cf6041e, 0x860209c97c01e4a2, 0x549bf69bb27653e2, 0xb18db91aca634c06],
    [0xb9cde559fd07892e, 0x069336ef4460fd50, 0x20c2567926d4ad02, 0xf20ef184390ff638, 0xa6348b5b1d000e73, 0x917d3dc854ade8d3, 0x8803ced2351f413a, 0x3cceaf75bdb701e7],
    [0x28f2d418bc3b36ef, 0x9b96b4b6f6be9051, 0xe336dece22361117, 0x7b3ff51464284c57, 0x137ebdace134dccc, 0x393e3c3c358a0219, 0x533d1d163a900e02, 0x64b41d90b94a24b4],
    [0x6fd98f659305d17c, 0x07696929664946bd, 0x913d5b62131ec1f5, 0x9c63f09f0fbdeea1, 0xa9a8055442f9dc20, 0x9900a2ef1e0a4628, 0x9d8ae593a6d8975b, 0x9a7222a8fcc758bb],
    [0x4e87a627ef7f20a4, 0x8a5929c2de99a2f8, 0xe67e32b795bffec9, 0x906d171284639414, 0x29b550e200543d5c, 0xfe0a005b19205d91, 0xed6dc192444d0311, 0x4c568d6244486c75],
    [0x96647b2f0557673c, 0x70798373ebd14da3, 0xaa4fb5e70e923b60, 0xaa5ec43367ba0081, 0xd41f815a5597a2bf, 0xd3952faa5df0da85, 0xbababd18b4514ce4, 0x77f026f90ad5534d],
    [0x7f37a89eaadc4a3c, 0x9e9ba610096a63fb, 0x03d30a78da4b0527, 0x54bd3a2bd178892b, 0x7adae3a06ddbf9d8, 0x5fa71714686a0f9c, 0x61e21ae48de01307, 0x347d902680ccb473],
    [0xc3ac6d0667f6c43f, 0x42f70e57daac08f2, 0x5363af4fa9ba9d70, 0x88aa4aae7e37538e, 0x32d3aaf70ef416a0, 0xef9de37e3200ecd2, 0xe628388ec4500a25, 0x6ae6365052099194],
    [0xd2d3006f798c9600, 0xdf5fdad0139ee798, 0x5ad9465c2f159814, 0x47f27c786a769492, 0x6a570d965302b0d0, 0xed670f724ada8f95, 0x91ab623103166cc2, 0xe6a09ad42cb93b44],
    [0xd3220f85d9ec38f4, 0x1b7d0b01124d9284, 0x3e86eb5b13abf9c0, 0x9fc2dab802b95c61, 0x52c34b23047805a9, 0xe82cb813a15295cf, 0x0b5a2ef22594f5eb, 0xbbe055ffe474a8b9],
    [0x31245afcea1b94ef, 0x3bda31e230331cd0, 0xb83865825da6d8ec, 0x012385c592e0a068, 0x804cc8f06d625564, 0x073d19b27ef1eb01, 0xf98073b9914954ac, 0x19ceab79db70347d],
    [0x632027dfccc14add, 0xfd0a685cebb69a89, 0xe292c27e3d454b3b, 0x44b141bde64dd488, 0x71acb4dad789e8ef, 0x95d89a1099568fb9, 0x6d2f28584662630a, 0xae1a43c981f93715],
    [0x256ad302c43ee2ba, 0x275bbb43e7aa6572, 0xc417dff728492086, 0x6ed1d445180363c3, 0x935e1f8057232927, 0x51ef669398967e9a, 0x491d7ab682b6b2b2, 0xeeacec7f8ecaa747],
    [0x70d88c067f2b68ea, 0x9ad0acbb57b9e52d, 0x725a47b44c418782, 0x96aeed28585a0d4b, 0x6f015b8f87b76388, 0x817c2ddeeedf957e, 0xfb5eec3c67b6a4c5, 0x195b72f3d3f721d6],
    [0xdc4c0acb055fcf0b, 0xa8cc3850f410be8b, 0x968400a104507861, 0x6fb972b089c3283c, 0x0ea20576abfe3197, 0xa911225f9c334942, 0xe57ea484c07c645e, 0x93374cfb072d7a08],
    [0x6bc043ca0e9516e3, 0x01b2cdacd8c6a5f6, 0xd03d8caea98c9f38, 0x762d186d6f8fe211, 0xfde0e98a96514877, 0xa048999a00e95d5e, 0xc064aa1793ef261d, 0x2589c394e9e92356],
    [0x45ad948db2109989, 0x65928b80ab302a13, 0x09a7ea0cc773250d, 0xa3e2afa22943c755, 0x90ec57eb552900e8, 0x0f7a563cc5aa239d, 0x151b3017005950ab, 0x47b32cc6b062deef],
    [0xba3ffe6c09e5153e, 0xbbcaf0b8dae7a27e, 0x681698e1b290cf29, 0x93231ba44664028b, 0xb75f8b76111e39f7, 0xe59f8d9d16dd7e41, 0xa60f4d5ae216b5bf, 0x3eb4126562d83af2],
    [0xec294ee45ed85e59, 0x12b80f9404f2b4a1, 0x625c4b51252460c8, 0xd780c252fe0d91d9, 0x064de22f10e1699c, 0x4138245290033ba5, 0x3b9318dd326efd58, 0xd686f1224af74568],
    [0x41e8e25161ebe8b1, 0x2051ebce31f85568, 0x067fc555c36cce36, 0xa1b0859e2b456aed, 0x4e82989dd0843c03, 0xdc0ecc7a964ed3a6, 0x292ef5234e96cf69, 0x360fdc58087774e9],
    [0xc0f30a0eb7632b78, 0xcfebc8a730c31b00, 0x9c94db3dfabd5395, 0xfa1f817bd9e9d17a, 0x1fa4591e57dcac9a, 0xed4a584c401229f0, 0x07198245f75bd985, 0x598e0c4894fb2941],
    [0xdb81a754da756730, 0x815f32678d9d22f0, 0xd64a41293e7d748a, 0x9296a59617a78e4a, 0x2e42e04f1eee10ee, 0x0f7dd66d2080a9ff, 0xae43ea33887a8c07, 0xdc8e3b2d81c24092],
    [0x7435922bdee5eb07, 0x11841fe6a6270243, 0xc117720928dff78a, 0x1d3e42e46048013c, 0xac4cc0e8ed4d877f, 0xfe7e706f38a2cf0c, 0x457fb723f9e067d0, 0xb5b70d1473419900],
];
