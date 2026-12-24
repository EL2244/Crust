//! The digest of moraine-flat-registered.md, section 1: digits, error digits, ct and the matrix side.
include!("kit/name.rs");
mod parts;

use flat_verify::Form;
use flat_verify::fp::Fp;
use flat_verify::fp::P;
use flat_verify::fq::F;
use flat_verify::link::Point;
use flat_verify::pins::Pin;
use flat_verify::pins::Rounding;
use flat_verify::planes;
use flat_verify::primes;
use flat_verify::primes::Rounds;
use parts::*;

/// A class whose size and rounding the tests change.
fn base() -> Pin {
    #[cfg(feature = "gf128")]
    return flat_verify::pins::PINS[0];
    #[cfg(not(feature = "gf128"))]
    flat_verify::pins::REGISTERED[0].base
}
/// One line of the digest's table, with the byte counts of ct and the ranges of the dropped parts.
struct Row {
    n: usize,
    ciphertexts: usize,
    bits: usize,
    dropped: [usize; 2],
    weights: [&'static [u64]; 2],
    in_slot: usize,
    slots: usize,
    bytes: [usize; 2],
    ranges: [u64; 2],
}
/// The line of the table for `n` of 6, 8 or 10.
const fn small(n: usize) -> Row {
    Row {
        n,
        ciphertexts: 1,
        bits: 7,
        dropped: [19, 33],
        weights: [&[1, 128, 4_000], &[1, 128, 16_384, 2_097_152, 65_523_616]],
        in_slot: 14,
        slots: 10,
        bytes: [15_360, 41_984],
        ranges: [524_383, 8_589_934_687],
    }
}
const TABLE: [Row; 5] = [
    small(6),
    small(8),
    small(10),
    Row {
        n: 12,
        dropped: [17, 30],
        weights: [&[1, 128, 904], &[1, 128, 16_384, 2_097_152, 6_340_996]],
        bytes: [17_920, 41_984],
        ranges: [131_191, 1_073_741_947],
        ..small(12)
    },
    Row {
        n: 14,
        ciphertexts: 2,
        bits: 4,
        dropped: [19, 32],
        weights: [
            &[1, 16, 256, 4_096, 30_584],
            &[1, 16, 256, 4_096, 65_536, 1_048_576, 16_777_216, 268_435_456],
        ],
        in_slot: 25,
        slots: 17,
        bytes: [31_744, 83_968],
        ranges: [524_295, 4_294_967_295],
    },
];
impl Row {
    fn pin(&self, digest: Rounding) -> Pin {
        Pin { n: self.n, digest, ..base() }
    }
    /// The error weights as (ciphertext, half, weight), in the order of the error digits.
    fn groups(&self) -> Vec<(usize, usize, u64)> {
        let half = |i: usize, h: usize| self.weights[h].iter().map(move |w| (i, h, *w));
        let one = |i: usize| half(i, 0).chain(half(i, 1));
        (0..self.ciphertexts).flat_map(one).collect()
    }
}
/// The element `X^k` of `F'`.
fn x_to(k: usize) -> Fp {
    Fp(core::array::from_fn(|t| (t == k).into()))
}
fn power(x: Fp, e: usize) -> Fp {
    (0..e).fold(Fp::ONE, |a, _| a * x)
}
fn eq(point: &[Fp], x: usize) -> Fp {
    let factor = |(b, y): (usize, &Fp)| if x >> b & 1 == 1 { *y } else { Fp::ONE - *y };
    point.iter().enumerate().map(factor).fold(Fp::ONE, |a, b| a * b)
}
#[test]
fn the_digests_are_those_of_the_table() {
    for row in &TABLE {
        let (rounded, whole) = (row.pin(Rounding::Rounded), row.pin(Rounding::Unrounded));
        let d = rounded.digits();
        assert_eq!(
            (d.ciphertexts(), d.bits, d.in_error_slot(), d.error_slots()),
            (row.ciphertexts, row.bits, row.in_slot, row.slots)
        );
        assert_eq!(1 << d.log_count(), 16 * row.ciphertexts);
        let kept = row.dropped.map(|o| 41 - o as u32);
        assert_eq!([&rounded, &whole].map(primes::kept_bits), [kept, [41; 2]]);
        assert_eq!([&rounded, &whole].map(primes::ct_bytes), row.bytes);
        assert_eq!([&rounded, &whole].map(|p| p.slots(5)), [5 + row.slots, 5]);
        let range = |h: usize| {
            let own = d.errors.iter().filter(|g| g.0 == h);
            own.map(|g| g.1 * ((1 << d.bits) - 1)).sum::<u64>()
        };
        assert_eq!([range(0), range(1)], row.ranges)
    }
}
#[test]
fn error_digits_follow_the_text() {
    for row in &TABLE {
        let all: Vec<_> = primes::error_digits(&row.pin(Rounding::Rounded)).collect();
        assert_eq!(all.len(), 16 * row.groups().len());
        for (f, e) in all.iter().enumerate() {
            assert_eq!((e.ciphertext, e.half, e.weight), row.groups()[f / 16]);
            assert_eq!((e.slot, e.digit, e.residue), (f / row.in_slot, f % row.in_slot, f % 16));
            assert!(e.slot < row.slots && row.bits * (e.digit + 1) <= 100)
        }
        assert_eq!(primes::error_digits(&row.pin(Rounding::Unrounded)).count(), 0)
    }
}
#[test]
fn places_fill_the_digits_in_order() {
    let more = [122, 146, 170, 194, 218, 242, 250, 251];
    let planes: Vec<usize> = (0..100).chain(more).collect();
    for (row, digits, sum) in [(&TABLE[3], 16, 1_912), (&TABLE[4], 27, 405)] {
        let parts = planes::digits(Form::Whole, row.bits);
        assert_eq!(parts.iter().map(|p| p.plane).collect::<Vec<_>>(), planes);
        for (t, p) in parts.iter().enumerate() {
            assert_eq!((p.segment, p.weight), (t / row.bits, 1 << (t % row.bits)))
        }
        assert_eq!(parts[107].segment + 1, digits);
        assert!(digits <= 16 * row.ciphertexts);
        assert_eq!(parts.iter().map(|p| p.weight).sum::<u32>(), sum)
    }
}
/// Field `v` of ct as the pair (c1, c2), each scaled back to 41 bits and read modulo `p`.
fn field(ct: &[u8], kept: [usize; 2], v: usize) -> [u64; 2] {
    let bit = |i: usize| u64::from(ct.get(i / 8).map_or(0, |b| b >> (i % 8) & 1));
    let read = |from: usize, n: usize| ((0..n).map(|i| bit(from + i) << i).sum::<u64>() << (41 - n)) % P;
    let from = v * (kept[0] + kept[1]);
    [read(from, kept[0]), read(from + kept[0], kept[1])]
}
/// The claim `cl'` of step 2 computed plainly, with `X^(step i)` on ciphertext `i`.
fn start_claim(ct: &[u8], kept: [usize; 2], count: usize, at: Fp, step: usize) -> Fp {
    let one = |i: usize| {
        let term = |sum: Fp, v: usize| {
            let [a, b] = field(ct, kept, v + 4096 * i);
            sum * at + pair([a, b])
        };
        x_to(step * i) * (0..4096).rev().fold(Fp::ZERO, term)
    };
    (0..count).map(one).sum()
}
#[test]
fn the_start_claim_reads_every_field() {
    let mut r = Random(1);
    for (row, digest) in TABLE[2..].iter().flat_map(|t| [(t, Rounding::Rounded), (t, Rounding::Unrounded)]) {
        let (pin, at) = (row.pin(digest), r.fp());
        let (kept, bytes) = (primes::kept_bits(&pin), primes::ct_bytes(&pin));
        let kept = kept.map(|k| k as usize);
        let random: Vec<u8> = (0..bytes).map(|_| r.word() as u8 | 1).collect();
        for ct in [&vec![255; bytes], &random, &random[..bytes - 3], &[]] {
            let want = start_claim(ct, kept, row.ciphertexts, at, 2);
            assert_eq!(primes::ct_claim(&pin, ct, at), want)
        }
        let claim = |ct: &[u8]| primes::ct_claim(&pin, ct, at);
        assert_ne!(claim(&random), claim(&random[..bytes - 1]))
    }
}
#[test]
fn the_ciphertexts_stay_apart() {
    let (pin, at) = (TABLE[4].pin(Rounding::Unrounded), Random(2).fp());
    let with_bit = |at: usize| {
        let mut ct = vec![0; primes::ct_bytes(&pin)];
        ct[at / 8] = 1 << (at % 8);
        ct
    };
    let [before, after, swapped] = [82 * (4096 + 77), 82 * 77 + 41, 82 * 77].map(with_bit);
    let claim = |ct: &[u8]| primes::ct_claim(&pin, ct, at);
    assert!(claim(&before) != claim(&after) && claim(&before) != claim(&swapped));
    let weak = |ct: &[u8]| start_claim(ct, [41; 2], 2, at, 1);
    assert_eq!(weak(&before), weak(&after))
}
/// Random points of the rounds, with the ring part zero.
fn points(r: &mut Random, pin: &Pin) -> Rounds {
    Rounds {
        ring: Point { slot: vec![F::ZERO; pin.n], coefficient: vec![F::ZERO; 8] },
        digest: Point { slot: r.fps(pin.n), coefficient: r.fps(8) },
        digit: r.fps(pin.digits().log_count()),
        transform: vec![F::ZERO; 8],
        ring_point: r.fp(),
        ring_claim: F::ZERO,
        digest_from_ct: r.fp(),
        digest_rest: r.fp(),
    }
}
#[test]
fn the_matrix_side_follows_the_text() {
    let mut r = Random(3);
    for (row, digest) in TABLE.iter().flat_map(|t| [(t, Rounding::Rounded), (t, Rounding::Unrounded)]) {
        let pin = row.pin(digest);
        let (p, sum, s) = (points(&mut r, &pin), r.fp(), (1 << row.n) - row.slots);
        let slots: Vec<Fp> = (s..pin.slots(s)).map(|j| eq(&p.digest.slot, j)).collect();
        let step = |(b, y): (usize, &Fp)| Fp::ONE - *y + *y * power(p.ring_point, 16 << b);
        let high = p.digest.coefficient.iter().enumerate().map(step);
        let high = high.fold(Fp::ONE, |a, b| a * b);
        let plain = |coordinates: usize, step: usize, shared: usize| {
            let term = |f: usize| {
                let (i, h, weight) = row.groups()[f / 16];
                eq(&p.digest.slot, s + f / row.in_slot)
                    * eq(&p.digit[..coordinates], f % row.in_slot)
                    * Fp::base(weight)
                    * x_to(h + step * i)
                    * power(p.ring_point, f % 16)
            };
            let count = 16 * row.groups().len() * (digest == Rounding::Rounded) as usize;
            let factor = p.digit.get(4).map_or(Fp::ONE, |y| Fp::ONE - *y + *y * x_to(shared));
            factor * sum - high * (0..count).map(term).sum()
        };
        let got = primes::side_value(&pin, &p, sum, &slots);
        assert_eq!(got, plain(p.digit.len(), 2, 2));
        if row.ciphertexts == 2 {
            assert_ne!(got, plain(5, 2, 0));
            let rounded = digest == Rounding::Rounded;
            assert_eq!([got != plain(4, 2, 2), got != plain(5, 0, 2)], [rounded; 2])
        }
        let index = [&p.digit[..4], &p.digest.coefficient].concat();
        assert_eq!(primes::ring_index(&p.digit, &p.digest.coefficient), index);
        let ct = vec![7; primes::ct_bytes(&pin)];
        assert_eq!(
            primes::digest_claim(&pin, &p, &ct),
            p.digest_from_ct * primes::ct_claim(&pin, &ct, p.ring_point) + p.digest_rest
        )
    }
}
