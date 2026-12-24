//! The autocorrelation and the spectrum of a public challenge.
use mldsa::Poly;
use mldsa::Q;

/// The conjugate pairs of roots of X^256 + 1.
pub(crate) const ROOTS: usize = 128;

/// 2^24 cos(pi i / 256), rounded.
const QUARTER: [i32; 129] = [
    16777216, 16775953, 16772163, 16765847, 16757007, 16745643, 16731757, 16715352, 16696429, 16674992,
    16651044, 16624588, 16595628, 16564169, 16530216, 16493773, 16454846, 16413442, 16369565, 16323224,
    16274424, 16223173, 16169479, 16113350, 16054795, 15993821, 15930439, 15864658, 15796488, 15725939,
    15653022, 15577747, 15500126, 15420172, 15337895, 15253308, 15166424, 15077256, 14985817, 14892122,
    14796184, 14698017, 14597637, 14495059, 14390298, 14283370, 14174291, 14063077, 13949745, 13834313,
    13716797, 13597215, 13475586, 13351928, 13226258, 13098597, 12968963, 12837376, 12703856, 12568423,
    12431097, 12291899, 12150850, 12007971, 11863283, 11716809, 11568571, 11418590, 11266890, 11113493,
    10958422, 10801701, 10643353, 10483403, 10321873, 10158790, 9994176, 9828057, 9660458, 9491405, 9320922,
    9149035, 8975771, 8801154, 8625213, 8447972, 8269459, 8089701, 7908725, 7726557, 7543226, 7358759,
    7173184, 6986529, 6798821, 6610090, 6420363, 6229669, 6038037, 5845495, 5652074, 5457801, 5262706,
    5066819, 4870169, 4672785, 4474698, 4275936, 4076531, 3876512, 3675909, 3474752, 3273072, 3070900,
    2868265, 2665197, 2461729, 2257890, 2053710, 1849222, 1644455, 1439440, 1234209, 1028791, 823219, 617523,
    411733, 205882, 0,
];

/// COS[i], for i below 512.
fn cosine(i: usize) -> i32 {
    if i <= 128 {
        QUARTER[i]
    } else if i <= 256 {
        -QUARTER[256 - i]
    } else if i <= 384 {
        -QUARTER[i - 256]
    } else {
        QUARTER[512 - i]
    }
}

/// Tables of cosines.
pub(crate) struct Tables {
    /// For each power i, the real parts of X^i at the roots 0 to 63, then the imaginary parts. The root 127 - t has
    /// the same parts up to signs that follow the parity of i.
    powers: Vec<[i32; ROOTS]>,
    /// kernel[j][t] is COS[j (2 t + 1) mod 512].
    pub kernel: Vec<[i32; ROOTS]>,
}

fn power_row(i: usize) -> [i32; ROOTS] {
    let mut out = [0; ROOTS];
    for t in 0..64 {
        out[t] = cosine(i * (2 * t + 1) % 512);
        out[64 + t] = cosine((i * (2 * t + 1) + 384) % 512);
    }
    out
}
fn kernel_row(j: usize) -> [i32; ROOTS] {
    let mut out = [0; ROOTS];
    for t in 0..ROOTS {
        out[t] = cosine(j * (2 * t + 1) % 512);
    }
    out
}
impl Tables {
    pub(crate) fn new() -> Self {
        let (mut powers, mut kernel) = (Vec::with_capacity(256), Vec::with_capacity(ROOTS));
        for i in 0..256 {
            powers.push(power_row(i));
        }
        for j in 0..ROOTS {
            kernel.push(kernel_row(j));
        }
        Self { powers, kernel }
    }
}

/// A challenge as the places of its nonzero coefficients, and as a string whose windows are the rows of the product.
pub(crate) struct Sparse {
    pub len: usize,
    pub at: [u8; 64],
    /// Entry 255 - x is the coefficient of X^x, for x from -256 to 255, where X^256 = -1.
    pub back: [i16; 512],
}
impl Sparse {
    /// From coefficients -1, 0 and 1, of which the first 63 nonzero ones are listed.
    pub(crate) fn of_signs(c: &[i16; 256]) -> Self {
        let mut s = Self { len: 0, at: [0; 64], back: [0; 512] };
        for i in 0..256 {
            s.back[255 - i] = c[i];
            s.back[511 - i] = 0i16.wrapping_sub(c[i]);
            s.at[s.len % 64] = i as u8;
            s.len += usize::from(c[i] != 0 && s.len < 63);
        }
        s
    }
    /// From a challenge with q - 1 for -1.
    pub(crate) fn of(c: &Poly) -> Self {
        let mut signs = [0i16; 256];
        for i in 0..256 {
            signs[i] = i16::from(c[i] == 1) - i16::from(c[i] == Q - 1);
        }
        Self::of_signs(&signs)
    }
    /// The coefficient at the listed place number a.
    pub(crate) fn sign(&self, a: usize) -> i16 {
        self.back[255 - usize::from(self.at[a])]
    }
    /// Row i of the matrix of the product by c.
    pub(crate) fn row(&self, i: u8) -> &[i16] {
        let from = 255 - usize::from(i);
        &self.back[from..from + 256]
    }
    /// auto(c): coefficients 0 to 127 of c c*.
    pub(crate) fn auto(&self) -> [i32; ROOTS] {
        let mut sum = [0i16; ROOTS];
        for a in 0..self.len {
            let (from, sign) = (255 - usize::from(self.at[a]), self.sign(a));
            let window = &self.back[from..from + ROOTS];
            for j in 0..ROOTS {
                sum[j] = sum[j].wrapping_add(window[j].wrapping_mul(sign));
            }
        }
        let mut out = [0; ROOTS];
        for j in 0..ROOTS {
            out[j] = i32::from(sum[j]);
        }
        out
    }
    /// Spec(c): upper bounds on 2^8 |c(zeta^(2 t + 1))|^2. Each term is off by at most one half, which the added 49
    /// covers.
    pub(crate) fn spectrum(&self, tables: &Tables) -> [u32; ROOTS] {
        let mut sums = [[0i32; ROOTS]; 2];
        for a in 0..self.len {
            let at = usize::from(self.at[a]);
            add_signed(&mut sums[at % 2], &tables.powers[at], i32::from(self.sign(a)) >> 1);
        }
        let mut out = [0; ROOTS];
        for t in 0..64 {
            let (even, odd) = (&sums[0], &sums[1]);
            out[t] = square(even[t].wrapping_add(odd[t]), even[64 + t].wrapping_add(odd[64 + t]));
            out[127 - t] = square(even[t].wrapping_sub(odd[t]), even[64 + t].wrapping_sub(odd[64 + t]));
        }
        out
    }
}
/// Adds x under the mask 0, and -x under the mask -1.
#[inline(always)]
fn add_signed(sum: &mut [i32; ROOTS], x: &[i32; ROOTS], mask: i32) {
    for t in 0..ROOTS {
        sum[t] = sum[t].wrapping_add((x[t] ^ mask).wrapping_sub(mask));
    }
}
#[inline(always)]
fn square(re: i32, im: i32) -> u32 {
    let (a, b) = (u64::from(re.unsigned_abs()) + 49, u64::from(im.unsigned_abs()) + 49);
    (a.wrapping_mul(a).wrapping_add(b.wrapping_mul(b)) >> 40) as u32 + 1
}

#[cfg(feature = "trial-rows")]
pub mod units;
