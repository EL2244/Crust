//! The latent of one attempt: a direction and a number u fixed before the toss, a rotation and a shift from the toss,
//! and a radius in the shell that the rank names.
pub mod direction;
pub mod late;
pub mod rotation;

use crate::hash::Digest;
use crate::hash::number;
use crate::params::DIM;
use crate::params::DIRECTION_BITS;
use crate::params::RADIUS_BITS;
use crate::params::RANK_BITS;
use crate::params::SHELLS;
use crate::params::TAILS;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::Label;
use crate::stream::WORDS;
use crate::wide;
use crate::wide::Wide;
use core::hint::black_box;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::latent::BITS;
use glaze::latent::Latent;
use rotation::CHUNK;
use rotation::Pairs;
use rotation::Rotation;
use rotation::Source;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What a signer fixes for an attempt before the toss.
pub struct Fixed {
    /// The direction, a unit vector with 80 bits after the point.
    pub direction: Vec<i128>,
    /// 2^13 times the direction, each coefficient rounded up or down at random with no bias.
    pub a: [i64; DIM],
    /// u, uniform below 2^32.
    pub u: u64,
}

impl Drop for Fixed {
    fn drop(&mut self) {
        self.direction.zeroize();
        self.a.zeroize();
        self.u.zeroize();
    }
}

/// Four bytes as a number.
fn word(d: &mut Draw) -> u64 {
    let mut b = [0u8; 4];
    d.fill(&mut b);
    u32::from_le_bytes(b) as u64
}

/// 2^13 x for x with 80 bits after the point, rounded up or down by 32 fresh bits.
fn round(x: i128, coin: u64) -> i64 {
    ((x >> (BITS - DIRECTION_BITS - 32)) as i64).wrapping_add(coin as i64) >> 32
}

/// Draws a direction, then four bytes for the rounding of each entry, then four for u.
pub fn fix(d: &mut Draw) -> Fixed {
    let direction = direction::draw(d);
    let mut a = [0i64; DIM];
    for i in 0..DIM {
        a[i] = round(direction[i], word(d));
    }
    Fixed { direction, a, u: word(d) }
}

/// What the toss gives for a signer and an attempt. All of it is public.
pub struct Twist {
    /// The shift of the rank, uniform below 2^32.
    pub shift: u64,
    /// The rotation.
    pub rotation: Rotation,
}

impl Source for Four {
    fn fill(&mut self, out: &mut [u64; CHUNK]) {
        for part in 0..CHUNK / (LANES * WORDS) {
            let block = self.block();
            for w in 0..WORDS {
                let at = LANES * (WORDS * part + w);
                out[at..at + LANES].copy_from_slice(&block[w]);
            }
        }
    }
}

/// The shift and rotation of a party for attempt k of block b. Four streams, numbered 0 to 3, hash the first half of
/// tr, their number in eight bytes, the second half of tr, b, k and the party, and give their words of eight bytes in
/// turn. The low 32 bits of the first word are the shift, the second word is not read, and the rotation reads on.
pub fn twist(tr: &Digest, b: usize, k: usize, party: usize) -> Twist {
    let mut first = [0u8; 32];
    first.copy_from_slice(&tr[..32]);
    let mut input = [0u8; 38];
    input[..32].copy_from_slice(&tr[32..]);
    input[32..34].copy_from_slice(&number(b));
    input[34..36].copy_from_slice(&number(k));
    input[36..].copy_from_slice(&number(party));
    let mut pairs = Pairs::new(Four::new(&Label::new("pingo/twist"), [&first; LANES], [0, 1, 2, 3], &input));
    let shift = pairs.word() & ((1 << RANK_BITS) - 1);
    Twist { shift, rotation: Rotation::read(&mut pairs) }
}

impl Twist {
    /// Whether the rotation makes the attempt void.
    pub fn void(&self) -> bool {
        self.rotation.void()
    }

    /// The matrix of the relation: 2^24 times the computed rotation, rounded to nearest, row by row.
    pub fn matrix(&self) -> Vec<i32> {
        self.rotation.matrix()
    }
}

/// All ones if a is below b, for both below 2^63.
pub fn below(a: u64, b: u64) -> u64 {
    black_box(((a.wrapping_sub(b) as i64) >> 63) as u64)
}

/// The largest l with rank < M p_l.
pub fn shell(rank: u64) -> usize {
    let mut l = 0u64;
    for j in 1..SHELLS {
        l = l.wrapping_add(below(rank, TAILS[j]) & 1);
    }
    l as usize
}

/// Bits after the point of a radius.
pub const RHO_BITS: u32 = 112;
/// The least radius of each shell, and one unit past the greatest of the last.
const STARTS: [i128; SHELLS + 1] = [
    41_538_374_868_278_621_028_243_970_633_760_768,
    80_667_434_722_977_357_488_922_043_499_626_854,
    83_130_868_561_794_918_875_080_867_591_945_350,
    84_303_234_364_911_321_716_009_848_535_334_048,
    85_618_905_906_977_177_458_512_754_159_644_984,
    86_865_427_610_358_779_449_060_163_957_106_719,
    88_014_978_473_359_776_383_025_752_184_604_197,
    89_356_864_461_093_635_390_568_473_133_504_576,
    90_529_881_150_376_468_655_532_497_519_491_217,
    91_845_336_243_184_242_198_108_277_755_773_160,
    93_079_240_668_993_208_317_922_225_026_953_814,
    94_747_970_870_714_836_358_234_174_521_721_756,
    96_941_159_297_611_287_196_989_851_401_554_442,
    99_481_322_147_239_302_727_122_257_297_521_083,
    102_765_522_093_563_724_349_311_506_716_109_048,
    106_959_475_408_516_917_541_838_429_881_626_123,
    124_707_552_175_572_167_233_524_294_494_162_123,
];
/// The scale of each shell, which makes the chance to keep a radius 1/32 in all shells.
const SCALES: [i128; SHELLS] = [
    626_335_181_821_643_335_931_383_650_761_800_439,
    619_605_926_231_529_613_916_761_352_809_771_562,
    619_486_408_747_376_517_417_006_691_232_926_844,
    619_765_539_237_104_841_060_332_277_523_717_695,
    620_331_556_070_945_010_964_873_358_859_687_415,
    621_118_323_335_487_177_139_920_752_851_161_640,
    622_192_589_442_465_541_115_520_684_905_412_103,
    623_551_836_948_503_747_538_484_141_549_075_664,
    625_145_877_703_397_323_502_455_406_995_970_851,
    627_061_603_606_032_140_042_832_725_593_940_971,
    629_503_623_844_585_380_452_472_361_826_051_710,
    633_216_397_431_021_688_573_056_571_658_889_114,
    638_575_080_162_513_166_419_188_602_096_873_809,
    646_053_676_352_973_400_933_964_233_242_171_596,
    657_227_024_924_739_035_271_860_124_698_058_706,
    677_239_929_995_903_324_191_072_196_603_320_248,
];

/// floor(2^120 / k!).
const fn series() -> [u128; 29] {
    let (mut out, mut k) = ([1 << 120; 29], 1);
    while k < 29 {
        out[k] = out[k - 1] / k as u128;
        k += 1;
    }
    out
}
const EXP: [u128; 29] = series();

/// floor(a b / 2^n), for n below 128 and a quotient below 2^128.
fn mul(a: u128, b: u128, n: u32) -> u128 {
    let (hi, lo) = fixed::wide_mul(a, b);
    (hi << (128 - n)) | (lo >> n)
}

/// The least radius of shell l, the distance to its greatest, and its scale. It reads all rows.
fn bounds(l: usize) -> (u128, u128, u128) {
    let (mut low, mut high, mut scale) = (0, 0, 0);
    for j in 0..SHELLS {
        let here = below(l as u64 ^ j as u64, 1);
        low = wide::pick(here, STARTS[j], low);
        high = wide::pick(here, STARTS[j + 1] - 1, high);
        scale = wide::pick(here, SCALES[j], scale);
    }
    (low as u128, high.wrapping_sub(low) as u128, scale as u128)
}

/// 2^120 times the chance to keep a radius: the power 256 of scale rho exp(5/4 - rho^2 / 512).
pub fn chance(rho: u128, scale: u128) -> u128 {
    let x = (5i128 << 117).wrapping_add(Wide::product(rho as i128, (rho as i128).wrapping_neg()).down(114))
        as u128;
    let mut e = 0;
    for k in (0..EXP.len()).rev() {
        e = EXP[k].wrapping_add(mul(e, x, 120));
    }
    let mut h = mul(mul(scale, rho, 116), mul(e, e, 120), 120);
    for _ in 0..8 {
        h = mul(h, h, 120);
    }
    h
}

/// The next bytes, at most 16, as a number.
pub fn number_of(d: &mut Draw, bytes: usize) -> u128 {
    let mut b = Zeroizing::new([0u8; 16]);
    d.fill(&mut b[..bytes]);
    u128::from_le_bytes(*b)
}

/// Finds the shell, draws the radius within it and forms the latent. A try reads 16 bytes for a uniform radius and 15
/// for the coin that keeps it. Its verdict is opened, since the rate is the same in all shells. The radius has 112 bits
/// after the point.
pub fn draw(d: &mut Draw, f: &Fixed, t: &Twist) -> Latent {
    let shell = shell(f.u.wrapping_add(t.shift) & ((1 << RANK_BITS) - 1));
    let (low, width, scale) = bounds(shell);
    let rho = loop {
        let rho = low.wrapping_add(fixed::wide_mul(width, number_of(d, 16)).0);
        if ct::open(number_of(d, 15).wrapping_sub(chance(rho, scale)) >> 127 == 1) {
            break rho as i128;
        }
    };
    let mut g = t.rotation.apply(&f.direction);
    for i in 0..DIM {
        g[i] = Wide::product(rho, g[i]).down(RHO_BITS);
    }
    // rho keeps RHO_BITS bits here, more than in Glaze, so only radius below reads it.
    Latent { shell, rho, g }
}

/// The radius times 2^12, rounded to nearest.
pub fn radius(l: &Latent) -> i64 {
    (l.rho.wrapping_add(1 << (RHO_BITS - RADIUS_BITS - 1)) >> (RHO_BITS - RADIUS_BITS)) as i64
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::params::ENDS;

    /// The numbers of the lines of one kind in vectors/latent.txt.
    pub fn lines(kind: &str) -> Vec<Vec<i128>> {
        let of = |l: &str| l.split(' ').skip(1).map(|x| x.parse().unwrap()).collect();
        include_str!("../vectors/latent.txt")
            .lines()
            .filter(|l| l.split(' ').next() == Some(kind))
            .map(of)
            .collect()
    }

    /// The generator of tests/latent_points.py.
    pub struct Steps(pub u64);

    impl Steps {
        pub fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 ^ (self.0 >> 29)
        }
        pub fn wide(&mut self) -> u128 {
            (self.next() as u128) << 64 | self.next() as u128
        }
    }

    /// The constants, and the chance to keep a radius: the program's value, and the exact one beside it.
    #[test]
    fn vector_radii() {
        for w in lines("l") {
            assert_eq!(bounds(w[0] as usize), (w[1] as u128, (w[2] - w[1]) as u128, w[3] as u128));
        }
        for w in lines("r") {
            let got = chance(w[1] as u128, bounds(w[0] as usize).2) as i128;
            assert!(got == w[2] && got <= w[3] && got + 5300 > w[3]);
        }
        assert_eq!((lines("l").len(), lines("r").len(), EXP[28]), (16, 96, 4_359_720));
    }

    #[test]
    fn shells_follow_the_rank() {
        for l in 0..SHELLS {
            let next = if l + 1 < SHELLS { TAILS[l + 1] } else { 0 };
            assert_eq!((shell(TAILS[l] - 1), shell(next)), (l, l));
        }
    }

    /// Radii have the moments and ends of their shells, and the rate of tries is 1/32 in each shell.
    #[test]
    fn radii_have_the_moments_and_ends_of_their_shells() {
        let mut d = Draw::new("pingo/test", &[b"radius"]);
        let n = 400_000;
        for w in lines("m") {
            let (l, (low, width, scale)) = (w[0] as usize, bounds(w[0] as usize));
            let (mean, var) = (w[1] as f64 / 2f64.powi(60), w[2] as f64 / 2f64.powi(60));
            let (mut rate, mut sum, mut sq) = (0.0, 0.0, 0.0);
            for i in 0..n {
                let word = ((i as u128) << 64 | d.u64() as u128) * (u64::MAX as u128 / n as u128);
                let rho = low + fixed::wide_mul(width, word).0;
                let (p, x) = (chance(rho, scale) as f64 / 2f64.powi(120), rho as f64 / 2f64.powi(112) - mean);
                (rate, sum, sq) = (rate + p, sum + p * x, sq + p * x * x);
            }
            assert!((32.0 * rate / n as f64 - 1.0).abs() < 1e-5, "shell {l}: {}", rate / n as f64);
            assert!((sum / rate).abs() < 1e-5 && (sq / rate / var - 1.0).abs() < 1e-4, "shell {l}");
            let entry = |rho: u128| radius(&Latent { shell: l, rho: rho as i128, g: Vec::new() });
            let least = if l > 0 { ENDS[l - 1] - 1 } else { 1 << 15 };
            assert!(entry(low) >= least && entry(low + width) <= ENDS[l]);
            assert_eq!((((low + width) >> 100) + 1) as i64, ENDS[l]);
        }
    }

    #[test]
    fn the_rounding_of_a_direction_has_no_bias() {
        for x in [0i128, 1 << 66, -(1 << 66), (5 << 67) + (1 << 60), -(7 << 67) - 12345] {
            // The mean over all coins is x cut to 32 bits below the unit.
            let (low, cut) = (x >> 67, (x >> 35) & 0xffff_ffff);
            let first_up = ((1i128 << 32) - cut) as u64;
            assert_eq!(round(x, 0) as i128, low);
            assert_eq!(round(x, first_up - 1) as i128, low);
            assert!(cut == 0 || round(x, first_up) as i128 == low + 1);
        }
        let mut d = Draw::new("pingo/test", &[b"round"]);
        let (mut sum, mut sq) = (0.0, 0.0);
        for _ in 0..100 {
            let f = fix(&mut d);
            let norm: i64 = f.a.iter().map(|x| x * x).sum();
            assert!(norm <= 8200 * 8200 && norm > 8184 * 8184 && f.u >> 32 == 0);
            for i in 0..DIM {
                let e = f.a[i] as f64 - f.direction[i] as f64 / 2f64.powi(67);
                (sum, sq) = (sum + e, sq + e * e);
            }
        }
        // An error has variance 1/6, twice that of rounding to nearest.
        let n = 100.0 * DIM as f64;
        assert!((sum / n).abs() < 4.5 * (1.0 / 6.0 / n).sqrt() && (sq / n - 1.0 / 6.0).abs() < 0.006);
    }

    /// Under one twist, latents are standard normal: shells 0 to 7 have their chances, and coordinates and
    /// norm have their moments. The matrix times a is close to 2^37 g / radius.
    #[test]
    fn latents_are_standard_normal() {
        let mut d = Draw::new("pingo/test", &[b"latent"]);
        let t = twist(&[3; 64], 1, 2, 3);
        let (n, matrix) = (1500, t.matrix());
        let (mut seen, mut first, mut second, mut norm) = ([0usize; SHELLS], 0.0, 0.0, 0.0);
        for i in 0..n {
            let f = fix(&mut d);
            let l = draw(&mut d, &f, &t);
            let g: Vec<f64> = l.g.iter().map(|&x| x as f64 / 2f64.powi(80)).collect();
            seen[l.shell] += 1;
            (first, second) = (first + g[0] + g[256], second + g[0] * g[0] + g[256] * g[256]);
            norm += g.iter().map(|x| x * x).sum::<f64>();
            if i < 5 {
                for r in 0..DIM {
                    let row: i64 = (0..DIM).map(|c| matrix[r * DIM + c] as i64 * f.a[c]).sum();
                    let got = row as f64 * radius(&l) as f64 / 2f64.powi(49);
                    assert!((got - g[r]).abs() < 0.006, "{got} {}", g[r]);
                }
            }
        }
        let n = n as f64;
        for l in 0..8 {
            let p = (TAILS[l] - TAILS[l + 1]) as f64 / 2f64.powi(32);
            assert!((seen[l] as f64 / n - p).abs() < 4.5 * (p * (1.0 - p) / n).sqrt(), "shell {l}");
        }
        assert!(
            (first / (2.0 * n)).abs() < 4.5 / (2.0 * n).sqrt() && (second / (2.0 * n) - 1.0).abs() < 0.12
        );
        assert!((norm / n - 257.0).abs() < 4.5 * (514.0 / n).sqrt());
    }

    #[test]
    fn a_twist_names_block_attempt_and_party() {
        let shift = |tr, b, k, p| twist(&[tr; 64], b, k, p).shift;
        let all =
            [shift(0, 0, 0, 0), shift(1, 0, 0, 0), shift(0, 1, 0, 0), shift(0, 0, 1, 0), shift(0, 0, 0, 1)];
        assert!((1..5).all(|i| !all[..i].contains(&all[i])) && all[0] == shift(0, 0, 0, 0));
    }
}
