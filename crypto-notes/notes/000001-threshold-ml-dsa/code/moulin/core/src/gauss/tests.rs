use core::array::from_fn;

use num_bigint::BigInt;
use sha3::{Digest as _, Sha3_256};

use super::tables::WIDE;
use super::*;
use crate::field::{Fp, Fq, P};
use crate::gauss::widths::*;

fn draws() -> DrawKey {
    DrawKey::new(&[7; 64])
}

/// Values in one word, on the streams that wide reads.
fn narrow(draws: &DrawKey, name: &str, number: usize, gaussian: Gaussian, count: usize) -> Short {
    sample(from_fn(|j| stream(draws, name, number, j)), gaussian, count)
}

fn by_definition(table: &[u128], bytes: [u8; 16]) -> i128 {
    let x = u128::from_le_bytes(bytes);
    let size = table.iter().filter(|&&c| c > x >> 1).count() as i128;
    if x & 1 == 1 { -size } else { size }
}

/// The draws of the scan on these integers, up to 256 of them.
fn scanned_on(integers: &[u128]) -> Vec<i128> {
    Scan::new(Four::new(from_fn(|j| draws().stream("unread", j as u16)))).on(integers)
}

#[test]
fn the_tables_have_the_digests_that_are_specified() {
    let digest = |table: &[u128]| {
        harness::hex(&Sha3_256::digest(table.iter().flat_map(|c| c.to_le_bytes()).collect::<Vec<_>>()))
    };
    assert!(digest(&WIDE).starts_with("57d99d3c505232d6"));
    // Control: a table whose last entry is one less has another digest.
    let mut other = WIDE;
    other[154] -= 1;
    assert!(!digest(&other).starts_with("57d99d3c"));
}

#[test]
fn draws_give_the_check_figures() {
    let fixed = [u128::MAX / 3, u128::MAX / 3 * 2, 1];
    assert_eq!(scanned_on(&fixed), [-13, 6, -155]);
    // Value 0 of the vector (x, 0) reads the first stream of that name, whose bytes the label of the draw fixes.
    let mut stream = DrawKey::new(&[0; 64]).stream("x", 0);
    let single: Vec<_> = (0..8).map(|_| by_definition(&WIDE, stream.bytes())).collect();
    assert!(wide(&DrawKey::new(&[0; 64]), "x", 0, Gaussian::levels(1), 32).iter().step_by(4).eq(&single));
}

/// u = c_k - 1 gives the size k and u = c_k gives k - 1, so a scan that is cut short or that drops a word fails here,
/// where hashed bytes never reach.
#[test]
fn draws_turn_at_every_entry() {
    for (k, &c) in (1..).zip(&WIDE) {
        let near = [c - 1, c, c + 1, c ^ 1 << 63, c ^ 1 << 64, c | u64::MAX as u128, c >> 64 << 64];
        let integers: Vec<_> = near.iter().flat_map(|&u| [u << 1, u << 1 | 1]).collect();
        let drawn = scanned_on(&integers);
        assert_eq!(drawn[..4], [k, -k, k - 1, 1 - k]);
        assert!(
            drawn.iter().zip(&integers).all(|(&drawn, x)| drawn == by_definition(&WIDE, x.to_le_bytes()))
        );
    }
    assert_eq!(scanned_on(&[u128::MAX, u128::MAX - 1]), [0, 0]);
}

const GAUSSIANS: [Gaussian; 5] =
    [WIDE_MASK, SHARED_DITHERS[0][0], SHARED_DITHERS[0][1], SHARED_DITHERS[62][0], SHARED_DITHERS[62][1]];

/// Each gaussian's values, summed from the draws of their streams in integers, and in each type that holds the gaussian.
#[test]
fn each_value_sums_the_draws_of_its_own_stream_in_order() {
    for (number, gaussian) in GAUSSIANS.into_iter().chain([Gaussian::plus(2, 30)]).enumerate() {
        let mut streams: [_; 4] = from_fn(|j| draws().stream("x", (4 * number + j) as u16));
        let value = |i: usize| {
            gaussian
                .weights()
                .into_iter()
                .map(|w| w as i128 * by_definition(&WIDE, streams[i % 4].bytes()))
                .sum()
        };
        let wanted: Vec<i128> = (0..203).map(value).collect();
        assert_eq!(wide(&draws(), "x", number, gaussian, 203)[..], wanted, "{gaussian:?}");
        assert!(
            narrow(&draws(), "x", number, gaussian, 203).iter().map(|&x| x as i128).eq(wanted),
            "{gaussian:?}"
        );
    }
    // Control: one draw fewer gives other values.
    assert_ne!(wide(&draws(), "x", 4, Gaussian::levels(12), 8)[0], wide(&draws(), "x", 4, WIDE_MASK, 8)[0]);
}

#[test]
fn weights_and_tops_are_those_that_are_specified() {
    assert_eq!((&WEIGHTS[..5], WEIGHTS[13]), (&[1, 6, 41, 281, 1_926][..], 64_300_051_206));
    let weights = |gaussian: Gaussian| gaussian.weights();
    assert_eq!([Gaussian::levels(3), Gaussian::plus(3, 7)].map(weights), [&[1, 6, 41][..], &[1, 6, 41, 7]]);
    assert_eq!([Gaussian::levels(3), Gaussian::plus(3, 7)].map(Gaussian::top), [48 * 155, 55 * 155]);
}

fn fits(values: impl ExactSizeIterator<Item = i128>, s: f64) -> bool {
    let (reach, count) = ((14.0 * s) as i128, values.len() as f64);
    let weights: Vec<f64> = (-reach..=reach).map(|x| (-(x * x) as f64 / (2.0 * s * s)).exp()).collect();
    let (total, mut seen) = (weights.iter().sum::<f64>(), vec![0.0; weights.len()]);
    values.for_each(|x| seen[(x + reach) as usize] += 1.0);
    let (mut classes, mut rest) = (Vec::new(), (0.0, 0.0));
    for (seen, wanted) in seen.into_iter().zip(weights.iter().map(|weight| count * weight / total)) {
        if wanted >= 20.0 { classes.push((seen, wanted)) } else { rest = (rest.0 + seen, rest.1 + wanted) }
    }
    let sum: f64 = classes.iter().chain([&rest]).map(|(seen, wanted)| (seen - wanted).powi(2) / wanted).sum();
    sum < classes.len() as f64 + 8.0 * (2.0 * classes.len() as f64).sqrt()
}

#[test]
fn counts_of_draws_fit_their_gaussians() {
    let one = wide(&draws(), "one", 0, Gaussian::levels(1), 1 << 22);
    let three = wide(&draws(), "three", 0, Gaussian::levels(3), 1 << 22);
    assert!(fits(one.iter().copied(), 13.2));
    assert!(fits(three.iter().copied(), 13.2 * 1_718f64.sqrt()));
    assert!([13.13, 13.27].iter().all(|&s| !fits(one.iter().copied(), s)));
    assert!(!fits(three.iter().copied(), 13.5 * 1_718f64.sqrt()));
    // Control: a step from 1 to 30 leaves ripples, though the deviation is that of its weights.
    let long = wide(&draws(), "long", 0, Gaussian::plus(1, 30), 1 << 22);
    assert!(!fits(long.iter().copied(), 13.2 * 901f64.sqrt()));
}

/// log2 of the deviation of Wide against that of its weights, and of each dither against fw P/√(32 (f + 1)). On 2^16
/// values it errs by 0.004 bit.
#[test]
fn wide_gaussians_have_the_deviations_that_are_specified() {
    let measured = |gaussian: Gaussian, number: usize| {
        let values: Vec<f64> =
            wide(&draws(), "x", number, gaussian, 1 << 16).iter().map(|&x| x as f64).collect();
        let mean = |power| values.iter().map(|&x| x.powi(power)).sum::<f64>() / values.len() as f64;
        assert!(mean(1).abs() < mean(2).sqrt() / 50.0 && (mean(4) / mean(2).powi(2) - 3.0).abs() < 0.15);
        mean(2).log2() / 2.0
    };
    // 13.2 times the root of the sum of the squares of w_1 to w_13, as Python's integers give it.
    assert!((measured(WIDE_MASK, 0) - 36.865).abs() < 0.025);
    // Control: one draw fewer, or the last draw twice.
    let other = [Gaussian::levels(12), Gaussian { extra: WEIGHTS[12], ..WIDE_MASK }];
    assert!(other.into_iter().all(|other| (measured(other, 0) - 36.865).abs() > 0.4));
    // The whole dithers reach fw P/√32 or just above, with fw 64,610 and 10,230, and the gaussian at f a share 1/(f + 1) of
    // their variance or just above.
    for (f, part, fw) in [1, 8, 63].into_iter().flat_map(|f| [(f, 1, 64_610.0), (f, 2, 10_230.0)]) {
        let aim = (fw * P as f64 / (32.0 * (f + 1) as f64).sqrt()).log2();
        let got = measured(shared_dither(f, part), 20 + part + 2 * f);
        assert!(got > aim - 0.02 && got < aim + 0.05, "f {f} part {part}: {got} against {aim}");
    }
}

/// The numbers reach past the dithers of the largest batch, and the streams come from G itself.
#[test]
fn each_kind_of_vector_reads_the_streams_of_its_number() {
    for number in [0, 1, 63, 64, 127, 128, 197, 255, 256, 4_095, 16_383] {
        let stream = |j: usize| {
            crate::hash::g(crate::labels::DRAW, &[&[7; 64], b"n", &((4 * number + j) as u16).to_le_bytes()])
        };
        let mut streams: [_; 4] = from_fn(stream);
        let first: [i128; 8] = from_fn(|i| by_definition(&WIDE, streams[i % 4].bytes()));
        assert_eq!(wide(&draws(), "n", number, Gaussian::levels(1), 8)[..], first, "{number}");
        assert_eq!(
            narrow(&draws(), "n", number, Gaussian::levels(1), 8)[..],
            first.map(|x| x as i64),
            "{number}"
        );
    }
    // Control: a number whose streams pass two bytes is refused.
    assert!(std::panic::catch_unwind(|| wide(&draws(), "n", 16_384, Gaussian::levels(1), 8)).is_err());
}

#[test]
fn no_two_vectors_read_one_stream() {
    let mut seen = std::collections::BTreeSet::new();
    for (name, number) in ["a", "b"].into_iter().flat_map(|name| (0..9).map(move |number| (name, number))) {
        let values = wide(&draws(), name, number, GAUSSIANS[1], 4);
        assert!(values.iter().all(|&x| seen.insert(x)), "the first values of all streams differ");
    }
    let [a, b] = [DrawKey::new(&[8; 64]), draws()].map(|draws| wide(&draws, "a", 0, GAUSSIANS[1], 4)[0]);
    assert_ne!(a, b);
}

/// Each gaussian with all its draws at the top of the table, with either sign.
#[test]
fn each_gaussian_at_its_top_fits_the_words_that_hold_it() {
    for (sign, gaussian) in [1, -1].into_iter().flat_map(|sign| GAUSSIANS.map(|gaussian| (sign, gaussian))) {
        let top = gaussian.weights().into_iter().map(i128::from).sum::<i128>() * 155 * sign;
        // Sixteen bytes that are 0 but for the sign give the top of the table.
        let top_bytes = [[(sign < 0) as u8].as_slice(), &[0; 15]].concat().repeat(64);
        assert!(
            sample(from_fn(|_| Stream::given(top_bytes.clone())), gaussian, 5)
                .iter()
                .all(|&x| x as i128 == top),
            "{gaussian:?}"
        );
    }
    // Control: a gaussian is refused if one word cannot hold its top.
    let refused =
        |extra| std::panic::catch_unwind(|| given::gaussian([&[]; 4], Gaussian::plus(1, extra), 1)).is_err();
    assert_eq!([0, 1].map(|more| refused((1 << 62) / 155 - 1 + more)), [false, true]);
}

/// Given bytes reach what hashed bytes do not: each end of a table and of a prime.
#[test]
fn draws_on_given_bytes_read_them_as_streams() {
    let bytes = |j: u16| draws().stream("given", j).bytes::<4_000>();
    let streams = [0, 1, 2, 3].map(bytes);
    let given = streams.each_ref().map(|bytes| &bytes[..]);
    assert_eq!(
        given::gaussian(given, Gaussian::levels(1), 999),
        narrow(&draws(), "given", 0, Gaussian::levels(1), 999)[..]
    );
    assert_eq!(given::gaussian(given, GAUSSIANS[1], 40), narrow(&draws(), "given", 0, GAUSSIANS[1], 40)[..]);
    let values = draws().stream("given", 0).values::<Fp>(500);
    assert!(given::modulo(given[0], P, 500).into_iter().eq(values.iter().map(|x| x.value())));
    // Zero bytes follow, which give the top of a table.
    assert_eq!(
        given::gaussian([&[1], &[], &[0xff; 16], &[]], Gaussian::levels(1), 6),
        [-155, 155, 0, 155, 155, 155]
    );
    for p in [P, crate::field::Q.into()] {
        let width = (p.ilog2() / 8 + 1) as usize;
        let words = [p, p + 1, p - 1, 5].map(|x| x.to_le_bytes()[..width].to_vec()).concat();
        assert_eq!(given::modulo(&words, p, 3), [p - 1, 5, 0]);
    }
    // Control: other bytes give other values.
    assert_ne!(
        given::gaussian([given[1], given[0], given[2], given[3]], Gaussian::levels(1), 99),
        given::gaussian(given, Gaussian::levels(1), 99)
    );
}

#[test]
fn draws_have_the_figures_of_another_program() {
    let stream = || DrawKey::new(&[0; 64]).stream("x", 0);
    assert_eq!(
        (stream().value::<Fp>().value(), stream().value::<Fq>().value()),
        (6_238_195_100_595, 6_761_395)
    );
    let mut last = [0; 16];
    last[15] = 0x7f;
    let inputs =
        [[0x55; 16], [0xaa; 16], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0; 16], [0xff; 16], last]
            .map(u128::from_le_bytes);
    assert_eq!(scanned_on(&inputs), [-13, 6, -155, 155, 0, 9]);
    let variance = |c: &[u128]| {
        let m = |k: usize| c[k] - c.get(k + 1).copied().unwrap_or(0);
        let sum: BigInt = (0..c.len()).map(|k| BigInt::from((k + 1) * (k + 1)) * m(k)).sum();
        sum * 1_000_000 / (BigInt::from(1) << 127)
    };
    assert_eq!(variance(&WIDE), BigInt::from(174_239_999));
    assert_eq!((&WEIGHTS[..6], WEIGHTS[19]), (&[1, 6, 41, 281, 1_926, 13_201][..], 6_666_757_908_520_326));
    let describe = |gaussian: Gaussian| {
        let weights: Vec<String> = gaussian.weights().into_iter().map(|w| w.to_string()).collect();
        let digest = harness::hex(&Sha3_256::digest(weights.join(",").as_bytes())[..4]);
        (weights.len(), gaussian.extra, digest, gaussian.top().to_string())
    };
    let figures_of = [
        (WIDE_MASK, 13, 0, "f4177b28", "1702482805115"),
        (WHOLE_DITHER[0], 21, 12_578_413_021_757_440, "f437c13b", "3159518316376566925"),
        (WHOLE_DITHER[1], 20, 2_034_096_511_385_600, "459a12ba", "491801781448281195"),
    ];
    for (gaussian, reads, extra, digest, top) in figures_of {
        assert_eq!(describe(gaussian), (reads, extra, digest.to_string(), top.to_string()), "{gaussian:?}");
    }
    let narrow = [
        (1, [20, 7_511_863_440_965_632, 19, 1_260_040_325_431_296]),
        (8, [19, 4_661_929_301_770_240, 18, 739_971_325_493_248]),
        (63, [19, 1_488_738_744_008_704, 18, 243_266_947_645_440]),
    ];
    for (f, figures) in narrow {
        let [a, b] = [1, 2].map(|part| shared_dither(f, part));
        assert_eq!([a.draws as u64, a.extra, b.draws as u64, b.extra], figures, "f = {f}");
    }
    // Control: a gaussian with one draw fewer has another hash.
    assert_ne!(describe(Gaussian::levels(12)).2, "f4177b28");
}

#[test]
fn the_small_scan_follows_its_table_and_its_gaussian() {
    let table = super::tables::SMALL;
    let bytes = Vec::from_iter(table.iter().flat_map(|c| c.to_le_bytes()));
    assert!(harness::hex(&Sha3_256::digest(bytes)).starts_with("9bff28feb77b9424"));
    let streams = || from_fn::<_, 4, _>(|j| draws().stream("small", j as u16));
    let (mut scan, mut plain) = (scan::SmallScan::new(Four::new(streams())), streams());
    let drawn = Vec::from_iter((0..1 << 18).flat_map(|_| scan.next()).map(|x| x as i128 - BIAS as i128));
    assert!(drawn[..999].iter().enumerate().all(|(i, &x)| x == by_definition(&table, plain[i % 4].bytes())));
    assert!(fits(drawn.iter().copied(), 4.2));
    // Controls: deviations that differ by one percent.
    assert!([4.16, 4.24].iter().all(|&s| !fits(drawn.iter().copied(), s)));
    // Each entry of the table is a turning point, for either sign.
    for (k, &c) in (1..).zip(&table) {
        let given = [(c - 1) << 1, (c - 1) << 1 | 1, c << 1, c << 1 | 1]
            .map(|x| Stream::given(x.to_le_bytes().to_vec()));
        let row = scan::SmallScan::new(Four::new(given)).next().map(|x| x as i64 - BIAS as i64);
        assert_eq!(row, [k, -k, k - 1, 1 - k]);
    }
}

#[test]
fn a_draw_key_with_a_half_of_zeros_is_empty() {
    let empty = |low: u8, high: u8| {
        DrawKey::new(&from_fn(|i| {
            if i == 31 {
                low
            } else if i == 32 {
                high
            } else {
                0
            }
        }))
        .empty()
    };
    assert_eq!([empty(1, 1), empty(0, 1), empty(1, 0)], [false, true, true]);
    assert!(!DrawKey::new(&from_fn(|i| u8::from(i % 32 < 2))).empty());
}
