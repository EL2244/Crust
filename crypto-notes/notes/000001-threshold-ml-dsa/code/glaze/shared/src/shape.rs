//! The key check in integers, and what shapes a nonce. For a rest x / D and the variances V_1, V_2 of the nonce's
//! integer draw, Gamma is the sum of x_j x_j* / (D^2 V) over the eleven polynomials. kappa is self-adjoint with integer
//! coefficients on the scale 2^14 / delta, and lies above 2^-10 and above the root of Gamma / (1 - omega^2) at each
//! root of X^256 + 1. All functions of kappa and Gamma are taken on their values at these roots.
use crate::params::Derived;
use crate::params::K;
use crate::params::KAPPA;
use crate::params::L;
use crate::params::LN2_WIDE;
use crate::params::Row;
use crate::wide;
use crate::wide::Wide;
use glaze::fixed;
use glaze::key::KeyCheck;
use glaze::ring;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// 2^120 cos(pi j / 256), rounded to nearest.
pub const COS: [i128; KAPPA + 1] = [
    1_329_227_995_784_915_872_903_807_060_280_344_576,
    1_329_127_907_361_475_680_826_626_763_934_244_751,
    1_328_827_657_164_103_520_532_853_731_409_434_135,
    1_328_327_290_409_374_709_247_012_893_938_237_882,
    1_327_626_882_450_682_015_557_247_551_709_075_781,
    1_326_726_538_766_887_715_635_931_900_032_568_494,
    1_325_626_394_946_438_864_562_626_945_484_958_598,
    1_324_326_616_666_948_174_931_089_950_807_060_932,
    1_322_827_399_670_243_577_784_911_761_655_670_506,
    1_321_128_969_732_890_223_326_130_180_628_377_579,
    1_319_231_582_632_189_360_675_084_068_439_570_037,
    1_317_135_524_107_659_217_125_150_388_870_216_292,
    1_314_841_109_818_003_677_730_263_972_812_955_052,
    1_312_348_685_293_575_245_583_792_484_885_500_286,
    1_309_658_625_884_339_441_692_093_619_853_024_279,
    1_306_771_336_703_348_480_812_731_591_333_479_495,
    1_303_687_252_565_732_735_913_851_516_381_637_234,
    1_300_406_837_923_219_178_915_757_083_991_193_010,
    1_296_930_586_794_186_658_996_655_721_435_732_778,
    1_293_259_022_689_268_551_880_381_507_085_963_788,
    1_289_392_698_532_513_984_073_458_135_789_504_658,
    1_285_332_196_578_119_504_881_140_027_015_945_524,
    1_281_078_128_322_743_746_106_340_978_289_549_308,
    1_276_631_134_413_418_274_521_167_675_387_242_711,
    1_271_991_884_551_068_505_397_945_340_445_046_553,
    1_267_161_077_389_659_206_495_279_775_125_297_303,
    1_262_139_440_430_979_780_815_283_506_358_082_903,
    1_256_927_729_915_085_173_081_372_650_716_019_905,
    1_251_526_730_706_408_899_133_128_923_695_229_043,
    1_245_937_256_175_565_349_197_090_727_142_824_402,
    1_240_160_148_076_859_165_171_835_436_315_075_760,
    1_234_196_276_421_520_138_564_577_833_013_345_270,
    1_228_046_539_346_682_719_437_376_742_195_207_522,
    1_221_711_862_980_129_867_566_971_331_600_364_389,
    1_215_193_201_300_821_614_896_751_187_513_685_480,
    1_208_491_535_995_229_343_166_338_634_010_057_102,
    1_201_607_876_309_497_412_248_128_222_553_524_393,
    1_194_543_258_897_454_403_105_763_640_736_395_313,
    1_187_298_747_664_496_864_322_303_907_947_083_089,
    1_179_875_433_607_369_072_731_611_005_493_893_173,
    1_172_274_434_649_862_936_731_671_497_047_772_248,
    1_164_496_895_474_462_785_270_069_901_379_574_131,
    1_156_543_987_349_960_396_177_133_470_555_751_342,
    1_148_416_907_955_066_224_389_399_642_832_817_099,
    1_140_116_881_198_043_393_563_626_822_666_803_780,
    1_131_645_157_032_391_613_538_773_098_432_408_466,
    1_123_003_011_268_608_780_970_005_289_849_206_133,
    1_114_191_745_382_058_611_145_287_594_180_806_162,
    1_105_212_686_316_973_235_412_479_860_799_096_894,
    1_096_067_186_286_620_280_704_837_867_159_879_905,
    1_086_756_622_569_664_525_267_695_806_274_120_688,
    1_077_282_397_302_754_797_771_937_848_907_013_113,
    1_067_645_937_269_367_355_464_326_947_265_411_493,
    1_057_848_693_684_937_540_765_246_343_947_236_434,
    1_047_892_141_978_312_074_696_022_284_711_323_954,
    1_037_777_781_569_554_899_616_556_137_319_004_157,
    1_027_507_135_644_140_032_896_055_286_342_772_530,
    1_017_081_750_923_565_437_242_516_030_924_154_318,
    1_006_503_197_432_422_452_398_338_369_063_006_732,
    995_773_068_261_955_866_688_873_342_630_171_502,
    984_892_979_330_150_235_407_433_324_538_531_181,
    973_864_569_138_378_576_154_744_589_853_976_614,
    962_689_498_524_650_088_944_207_602_303_863_797,
    951_369_450_413_494_061_058_690_946_927_050_569,
    939_906_129_562_517_623_222_788_173_740_722_879,
    928_301_262_305_675_524_560_224_172_193_901_039,
    916_556_596_293_290_588_963_974_507_254_289_597,
    904_673_900_228_864_004_842_088_460_320_064_037,
    892_654_963_602_715_083_641_492_216_325_194_153,
    880_501_596_422_490_600_022_388_544_219_288_219,
    868_215_628_940_584_297_985_358_154_534_827_113,
    855_798_911_378_507_612_570_910_138_041_203_062,
    843_253_313_648_253_115_886_949_368_180_611_619,
    830_580_725_070_692_649_104_283_336_415_383_947,
    817_783_054_091_052_548_625_676_820_649_752_750,
    804_862_227_991_508_814_812_828_957_996_689_056,
    791_820_192_600_945_505_381_704_386_202_077_094,
    778_658_912_001_920_062_784_580_584_185_719_156,
    765_380_368_234_879_705_522_641_438_477_545_921,
    751_986_560_999_673_427_312_607_740_534_830_883,
    738_479_507_354_404_555_302_404_965_860_898_120,
    724_861_241_411_669_219_032_893_708_217_440_268,
    711_133_814_032_226_475_514_914_409_224_984_776,
    697_299_292_516_146_222_574_039_946_043_702_738,
    683_359_760_291_481_412_451_239_099_146_340_363,
    669_317_316_600_511_450_478_929_042_677_906_108,
    655_174_076_183_604_029_422_488_762_890_930_268,
    640_932_168_960_743_008_732_134_009_639_903_224,
    626_593_739_710_770_299_435_105_923_947_890_056,
    612_160_947_748_390_059_660_467_505_324_313_225,
    597_635_966_598_983_842_776_589_943_403_593_065,
    583_020_983_671_285_669_783_895_418_276_388_674,
    568_318_199_927_966_319_892_958_315_014_788_888,
    553_529_829_554_176_448_082_117_582_994_312_758,
    538_658_099_624_098_445_821_901_831_801_755_313,
    523_705_249_765_557_261_029_523_415_251_125_990,
    508_673_531_822_740_685_630_297_997_568_868_078,
    493_565_209_517_079_903_810_070_568_171_615_807,
    478_382_558_106_341_371_100_701_712_874_878_706,
    463_127_864_041_981_363_807_665_248_228_640_216,
    447_803_424_624_814_799_924_264_402_992_396_284,
    432_411_547_659_050_186_541_487_249_223_237_542,
    416_954_551_104_742_794_817_861_983_107_383_782,
    401_434_762_728_718_401_782_783_903_392_194_870,
    385_854_519_754_020_168_573_795_117_120_173_564,
    370_216_168_507_931_447_118_518_717_955_380_165,
    354_522_064_068_627_521_731_887_270_575_315_490,
    338_774_569_910_509_498_576_664_017_547_265_656,
    322_976_057_548_273_754_398_939_572_098_161_814,
    307_128_906_179_770_546_370_409_070_365_336_678,
    291_235_502_327_705_567_217_118_260_097_561_249,
    275_298_239_480_238_404_062_550_878_834_039_083,
    259_319_517_730_532_025_535_172_787_767_079_734,
    243_301_743_415_307_579_661_833_279_024_756_140,
    227_247_328_752_458_934_864_960_869_543_324_796,
    211_158_691_477_781_537_980_720_926_574_066_565,
    195_038_254_480_870_296_595_901_314_985_591_280,
    178_888_445_440_241_318_143_173_287_306_866_900,
    162_711_696_457_732_455_078_692_146_933_062_385,
    146_510_443_692_237_714_075_153_454_833_233_806,
    130_287_126_992_830_687_481_049_581_775_058_926,
    114_044_189_531_332_257_307_870_765_582_306_090,
    97_784_077_434_377_905_697_507_998_205_323_143,
    81_509_239_415_040_041_179_538_556_968_763_591,
    65_222_126_404_060_817_041_060_257_472_886_725,
    48_925_191_180_750_976_790_195_633_177_583_562,
    32_620_888_003_610_311_989_478_491_112_336_646,
    16_311_672_240_725_359_659_488_398_689_095_291,
    0,
];
/// The scale 2^14 / delta times 2^96, rounded to nearest.
const UNIT: i128 = 479_417_659_432_418_521_236_688_814_732_512_927;
/// The least value of kappa at a root, 2^-10 on the scale, times 2^32 and rounded up.
const LEAST: i128 = 25_380_159_564_675;
/// The largest size of a coefficient of kappa.
const MOST: i128 = 1 << 18;
/// The largest size of a coefficient of a rest in each part. It lies past twelve deviations on each row.
const RANGE: [i64; 2] = [128, 32];
/// The variance that the rounding of a cell adds to the second part, rounded up.
const CELL: i64 = 5_592_406;

/// The variances of the nonce's integer draw in its two parts.
pub fn variances(row: &Row) -> [i64; 2] {
    let active = row.active as i64;
    [row.dev1 * row.dev1 / active, row.dev2 * row.dev2 / active - CELL]
}

/// What a signer derives from a rest that passes the key check.
pub struct Shape {
    /// The rest times D, in 5 + 6 polynomials.
    pub rest: Vec<[i64; 256]>,
    /// D.
    pub scale: i64,
    /// kappa.
    pub kappa: [i64; 256],
    /// The inverse of kappa (read in nats), with 96 bits after the point.
    pub inverse: [i128; 256],
    /// phi = kappa^-2 / (1 + sqrt(1 - Gamma kappa^-2)), with 96 bits after the point.
    pub phi: [i128; 256],
}

impl Drop for Shape {
    fn drop(&mut self) {
        self.rest.zeroize();
        self.kappa.zeroize();
        self.inverse.zeroize();
        self.phi.zeroize();
    }
}

type Half = Zeroizing<[i128; KAPPA]>;

/// 2^120 cos(pi (2 k + 1) t / 256).
fn cos(k: usize, t: usize) -> i128 {
    let j = (2 * k + 1) * t % 512;
    let j = if j > 256 { 512 - j } else { j };
    if j > 128 { -COS[256 - j] } else { COS[j] }
}

/// The values at the roots of the self-adjoint element with these coefficients, times 2^(120 - drop), rounded down.
fn roots(a: &[i128; KAPPA], drop: u32) -> Half {
    let mut out = Zeroizing::new([0; KAPPA]);
    for k in 0..KAPPA {
        let mut sum = Wide::ZERO;
        for t in 0..KAPPA {
            sum = sum.plus(Wide::product(a[t], cos(k, t)));
        }
        out[k] = sum.up(1).minus(Wide::of(a[0]).up(120)).down(drop);
    }
    out
}

/// The coefficients of the element with these values at the roots, times 2^127, plus add, over 2^drop, rounded down.
fn back(v: &[i128; KAPPA], add: Wide, drop: u32) -> Half {
    let mut out = Zeroizing::new([0; KAPPA]);
    for t in 0..KAPPA {
        let mut sum = add;
        for k in 0..KAPPA {
            sum = sum.plus(Wide::product(v[k], cos(k, t)));
        }
        out[t] = sum.down(drop);
    }
    out
}

/// All coefficients of the self-adjoint element.
fn whole(a: &[i128; KAPPA]) -> [i128; 256] {
    let mut out = [0; 256];
    out[0] = a[0];
    for t in 1..KAPPA {
        out[t] = a[t];
        out[256 - t] = -a[t];
    }
    out
}

/// The largest size of a coefficient of polynomial j of a rest times scale.
pub(crate) fn range(j: usize, scale: i64) -> i64 {
    RANGE[usize::from(j >= L)] * scale
}

/// Adds coefficients 0 to 127 of x x* to out, for a polynomial within its range. Its values lie below 2^28.4 in size,
/// so 64 products fit 64 bits.
pub(crate) fn add_square(x: &[i32; 256], out: &mut [i128; KAPPA]) {
    let mut long = Zeroizing::new([0i32; 256 + KAPPA]);
    long[..256].copy_from_slice(x);
    for i in 0..KAPPA {
        long[256 + i] = x[i].wrapping_neg();
    }
    for t in 0..KAPPA {
        for from in (0..256).step_by(64) {
            let (a, b, mut sum) = (&x[from..from + 64], &long[t + from..t + from + 64], 0i64);
            for i in 0..64 {
                sum = sum.wrapping_add((a[i] as i64).wrapping_mul(b[i] as i64));
            }
            out[t] = out[t].wrapping_add(sum as i128);
        }
    }
}

/// The values of Gamma at the roots, with 120 bits after the point, from the sums S_p of a rest within RANGE.
fn gamma(d: &Derived, first: &[i128; KAPPA], second: &[i128; KAPPA], scale: i64) -> Half {
    let v = variances(&d.row);
    let mut out = Zeroizing::new([0; KAPPA]);
    add_load(first, scale as u128 * scale as u128 * v[0] as u128, &mut out);
    add_load(second, scale as u128 * scale as u128 * v[1] as u128, &mut out);
    roots(&out, 120)
}

/// Adds the sums of one part over by, with 120 bits after the point.
fn add_load(squares: &[i128; KAPPA], by: u128, out: &mut [i128; KAPPA]) {
    for t in 0..KAPPA {
        // The quotient lies below 2^120 in size, so one more unit makes it positive.
        out[t] += Wide::of(squares[t] + by as i128).up(120).over(by) - (1 << 120);
    }
}

/// The square of the scale over 1 - omega^2, rounded up, where omega^2 V reaches both bounds for smoothing.
fn cover(row: &Row) -> i128 {
    let (v, floor) = (variances(row), [32 * 1183 * 1183, 1200 * 1200i64]);
    let part = usize::from(floor[1] as i128 * v[0] as i128 >= floor[0] as i128 * v[1] as i128);
    let square = fixed::mul_div(1 << 117, 1 << 117, fixed::mul_shift(LN2_WIDE, LN2_WIDE, 126));
    (fixed::mul_div(square, v[part] as i128, (v[part] - floor[part]) as i128) >> 64) + 1
}

/// The key check alone: the values of Gamma at the roots and the coefficients of kappa, or why the rest fails.
fn design(d: &Derived, rest: &[[i64; 256]], scale: i64) -> Result<(Half, Half), KeyCheck> {
    let mut outside = 0;
    for j in 0..L + K {
        let most = range(j, scale);
        for i in 0..256 {
            outside |= most.wrapping_sub(rest[j][i]) | most.wrapping_add(rest[j][i]);
        }
    }
    if ct::open(core::hint::black_box(outside) < 0) {
        return Err(KeyCheck::Range);
    }
    let (mut squares, mut x) = (Zeroizing::new([[0; KAPPA]; 2]), Zeroizing::new([0; 256]));
    for j in 0..L + K {
        for i in 0..256 {
            x[i] = rest[j][i] as i32;
        }
        add_square(&x, &mut squares[usize::from(j >= L)]);
    }
    after_squares(d, &squares[0], &squares[1], scale)
}

/// The same from line 2 on.
fn after_squares(
    d: &Derived,
    first: &[i128; KAPPA],
    second: &[i128; KAPPA],
    scale: i64,
) -> Result<(Half, Half), KeyCheck> {
    let g = gamma(d, first, second, scale);
    let big = cover(&d.row);
    let mut goal = Zeroizing::new([0; KAPPA]);
    for k in 0..KAPPA {
        let square = Wide::product(wide::larger(g[k] + 512, 0), big).down(56);
        goal[k] = wide::larger(Wide::of(square).root() + 1, LEAST);
    }
    let mut kappa = back(&goal, Wide::of(1).up(158), 159);
    raise(&goal, &mut kappa);
    tested(d, &kappa)?;
    Ok((g, kappa))
}

/// Raises the constant coefficient until each goal is met.
fn raise(goal: &[i128; KAPPA], kappa: &mut [i128; KAPPA]) {
    let values = roots(kappa, 88);
    let mut lack = goal[0] - values[0];
    for k in 1..KAPPA {
        lack = wide::larger(lack, goal[k] - values[k]);
    }
    kappa[0] += (lack + (1 << 32)) >> 32;
}

/// The tests on kappa.
fn tested(d: &Derived, kappa: &[i128; KAPPA]) -> Result<(), KeyCheck> {
    let mut outside = 0;
    for t in 0..KAPPA {
        outside |= (MOST - kappa[t]) | (MOST + kappa[t]);
    }
    if ct::open(wide::negative(outside) != 0) {
        return Err(KeyCheck::Range);
    }
    // 49 mean(kappa^2) + 44.76 sd(kappa^2) <= B^2 over the roots, on the coefficients of kappa^2.
    let (mut full, mut square) = (Zeroizing::new([0i64; 256]), Zeroizing::new([0i64; 256]));
    for t in 0..KAPPA {
        full[t] = kappa[t] as i64;
        full[(256 - t) % 256] = if t == 0 { kappa[0] as i64 } else { -kappa[t] as i64 };
    }
    wide::add_small(&full, &full, &mut square);
    let mut spread = 0i128;
    for i in 1..256 {
        spread += square[i] as i128 * square[i] as i128;
    }
    let room = d.b as i128 * d.b as i128 - 49 * square[0] as i128;
    let left = room.wrapping_mul(room).wrapping_mul(10_000).wrapping_sub(spread.wrapping_mul(4476 * 4476));
    if ct::open(wide::negative(room | left) != 0) {
        return Err(KeyCheck::Pad);
    }
    Ok(())
}

/// The key check of a rest times scale, in 5 + 6 polynomials.
#[cfg(any(test, feature = "dealer"))]
pub fn check(d: &Derived, rest: &[[i64; 256]], scale: i64) -> Result<(), KeyCheck> {
    design(d, rest, scale)?;
    Ok(())
}

/// The key check from line 2 on, on the sums S_p of a rest that has passed line 1.
pub(crate) fn check_squares(d: &Derived, squares: [&[i128; KAPPA]; 2], scale: i64) -> Result<(), KeyCheck> {
    after_squares(d, squares[0], squares[1], scale)?;
    Ok(())
}

/// The key check, then kappa, its inverse and phi.
pub fn shape(d: &Derived, rest: &[[i64; 256]], scale: i64) -> Result<Shape, KeyCheck> {
    let (g, kappa) = design(d, rest, scale)?;
    let values = roots(&kappa, 24);
    let (mut inverse, mut phi) = (Zeroizing::new([0; KAPPA]), Zeroizing::new([0; KAPPA]));
    for k in 0..KAPPA {
        inverse[k] = Wide::of(UNIT).up(96).over(values[k] as u128);
        let square = Wide::product(inverse[k], inverse[k]).down(96);
        let root = Wide::of((1 << 96) - Wide::product(g[k], square).down(120)).up(96).root();
        phi[k] = Wide::of(square).up(96).over(((1 << 96) + root) as u128);
    }
    let mut out = Shape {
        rest: rest.to_vec(),
        scale,
        kappa: [0; ring::N],
        inverse: whole(&back(&inverse, Wide::ZERO, 127)),
        phi: whole(&back(&phi, Wide::ZERO, 127)),
    };
    let full = Zeroizing::new(whole(&kappa));
    for i in 0..ring::N {
        out.kappa[i] = full[i] as i64;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params;

    /// The cover, B on its scale, the constant of (R8) and Theta of each row, from ln 2 at 640 bits.
    #[test]
    fn vectors_of_the_rows() {
        let want: [[i128; 4]; 10] = [
            [37022500021727, 398162, 7374370726287385786, 14323120023788740558],
            [37022500021727, 421156, 8250710194134210690, 14615665073563454606],
            [37319040924939, 258382, 3105488028661950010, 12544745358332120153],
            [37022500021727, 433258, 8731694441144026151, 14769634813163941229],
            [37139910741267, 511318, 12161510283153236263, 15762766351191869321],
            [37638699236161, 278350, 3604025039097932728, 12798791611872238885],
            [37583711434565, 372747, 6462992647779727454, 13999773392492560793],
            [37945232417819, 287427, 3842912289793779185, 12914275277907077513],
            [38519106958403, 299529, 4173333595727311692, 13068245017507564135],
            [39151406457385, 312236, 4534937411740177557, 13229911971821180357],
        ];
        for (row, want) in params::ROWS.iter().zip(want) {
            let d = params::derive(row);
            assert_eq!([cover(row), d.b as i128, d.half, d.tolerance], want);
        }
        assert_eq!(((UNIT >> 74) + 1, cos(0, 0), cos(1, 128), cos(127, 1)), (LEAST, 1 << 120, 0, -COS[1]));
    }

    /// (K2) at both ends and in each place, under a B that leaves (K3) aside.
    #[test]
    fn kappa_has_its_range_at_both_ends() {
        let d = Derived { b: 1 << 23, ..params::derive(&params::ROWS[0]) };
        for (t, sign) in [(0, 1), (0, -1), (1, 1), (1, -1), (KAPPA - 1, 1), (KAPPA - 1, -1)] {
            let with = |x: i128| {
                let mut kappa = [0; KAPPA];
                kappa[t] = sign * x;
                tested(&d, &kappa)
            };
            assert_eq!([with(1 << 18), with((1 << 18) + 1)], [Ok(()), Err(KeyCheck::Range)], "{t} {sign}");
        }
    }
}
