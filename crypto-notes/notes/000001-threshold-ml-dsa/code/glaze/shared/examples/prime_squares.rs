//! Three squares by a search for primes, the first row of Table 1 of proofs/pingo-fixed.md, and its time on one core.
//! For n = 1 mod 4 it tests n - y^2 at the even y nearest the root, by the strong test to the first nine prime bases,
//! which is exact below 2^61 [Jiang and Deng, Math. Comp. 83, 2014]. It keeps the first prime, or 1, and splits it by a
//! root of -1 and Euclid's steps. A square n is taken apart. All loops have fixed counts and choices use masks, but no
//! test of timing has been run. It calls no code of the crate.
//! Run: cargo run --release -p pingo --example prime_squares
use std::hint::black_box;
use std::time::Instant;

const BASES: [u64; 9] = [2, 3, 5, 7, 11, 13, 17, 19, 23];
/// Bits of 4x + 1 in (R1), (R3) with a rank of 36 bits, (R4), (R5), (R6) and the two ends of the gap.
const RANGES: [u32; 7] = [20, 72, 33, 24, 24, 67, 67];
const TRIES: u64 = 16_384;
/// Tries and bits of n - y^2 for a range.
type Size = fn(u32) -> (u64, u32);

/// All ones if a < b, for values below 2^63.
fn below(a: u64, b: u64) -> u64 {
    (a.wrapping_sub(b) as i64 >> 63) as u64
}

fn equal(a: u64, b: u64) -> u64 {
    below(a ^ b, 1)
}

fn pick(mask: u64, a: u64, b: u64) -> u64 {
    b ^ (mask & (a ^ b))
}

fn isqrt(n: u128) -> u64 {
    let mut root = 0u64;
    for bit in (0..37).rev() {
        let t = root | 1 << bit;
        root = pick(((n.wrapping_sub(t as u128 * t as u128) >> 127) as u64).wrapping_sub(1), t, root);
    }
    root
}

/// Arithmetic modulo an odd m below 2^52.01, in Montgomery's form with R = 2^64.
struct Modulo {
    m: u64,
    inverse: u64,
    one: u64,
}

impl Modulo {
    fn new(m: u64) -> Modulo {
        let mut inverse = m;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(inverse)));
        }
        let mut out = Modulo { m, inverse: inverse.wrapping_neg(), one: 0 };
        out.one = out.shifted(out.least(1));
        out
    }

    /// The least residue of a value below 2m.
    fn least(&self, x: u64) -> u64 {
        x.wrapping_sub(self.m & !below(x, self.m))
    }

    /// x R, for x below m.
    fn shifted(&self, mut x: u64) -> u64 {
        for _ in 0..64 {
            x = self.least(x << 1);
        }
        x
    }

    /// a b / R, below 2m for factors below 46m.
    fn times(&self, a: u64, b: u64) -> u64 {
        let t = (a as u128).wrapping_mul(b as u128);
        let q = (t as u64).wrapping_mul(self.inverse) as u128;
        (t.wrapping_add(q.wrapping_mul(self.m as u128)) >> 64) as u64
    }

    /// All ones if m is 1 or a prime, for m = 1 mod 4 of at most this many bits.
    fn prime(&self, bits: u32) -> u64 {
        let (e, less) = (self.m - 1, self.m - self.one);
        let twice = less + self.m;
        let (mut x, mut odd, mut pass) = ([self.one; 9], [self.one; 9], [0u64; 9]);
        for j in (1..bits).rev() {
            let (bit, whole) = ((e >> j & 1).wrapping_neg(), equal(e & ((1 << j) - 1), 0));
            for b in 0..9 {
                let square = self.times(x[b], x[b]);
                pass[b] |= whole & !bit & (equal(square, less) | equal(square, twice));
                x[b] = square.wrapping_mul(pick(bit, BASES[b], 1));
                odd[b] = pick(whole & bit, x[b], odd[b]);
            }
        }
        let mut all = !0;
        for b in 0..9 {
            let y = self.least(self.times(odd[b], self.one));
            all &= pass[b] | equal(y, self.one) | equal(y, less);
        }
        all | equal(self.m, 5) | equal(self.m, 13) | equal(self.m, 17)
    }

    /// (u, v) with u^2 + v^2 = m for a prime m or 1, if one of the numbers 2 to 255 is no square modulo m.
    fn split(&self) -> (u64, u64) {
        let (mut root, mut base) = (0, self.one);
        for _ in 2..256 {
            base = self.least(base + self.one);
            let mut x = self.one;
            for j in (2..53).rev() {
                x = self.times(x, x);
                x = pick(((self.m - 1) >> j & 1).wrapping_neg(), self.times(x, base), x);
            }
            let found = equal(self.least(self.times(x, x)), self.m - self.one);
            root = pick(found, self.least(self.times(x, 1)), root);
        }
        let (mut a, mut b, limit) = (self.m, root, isqrt(self.m as u128));
        for _ in 0..45 {
            let mut rest = 0;
            for j in (0..53).rev() {
                rest = 2 * rest + (a >> j & 1);
                rest -= b & !below(rest, b);
            }
            let more = below(limit, b);
            (a, b) = (pick(more, b, a), pick(more, rest, b));
        }
        (b, isqrt((self.m - b * b) as u128))
    }
}

fn three(n: u128, tries: u64, bits: u32) -> [u64; 3] {
    let root = isqrt(n);
    let (mut y, mut m, mut found) = (0, 1, 0);
    for i in 0..tries {
        let try_y = (root & !1).wrapping_sub(2 * i) & !below(root, 2 * i);
        let try_m = (n - try_y as u128 * try_y as u128) as u64;
        let first = Modulo::new(try_m).prime(bits) & !found;
        (y, m, found) = (pick(first, try_y, y), pick(first, try_m, m), found | first);
    }
    let ((u, v), square) = (Modulo::new(m).split(), equal((n - root as u128 * root as u128) as u64, 0));
    [pick(square, root, y), u & !square, v & !square]
}

fn serves(n: u128, tries: u64, bits: u32) -> bool {
    three(black_box(n), tries, bits).iter().map(|&x| x as u128 * x as u128).sum::<u128>() == n
}

fn main() {
    let mut state = 1u128;
    let mut draw = |bits: u32| {
        state = state.wrapping_mul(0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645).wrapping_add(1);
        (state >> (128 - bits)) & !3 | 1
    };
    let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let name = info.lines().find_map(|l| l.strip_prefix("model name")?.split(": ").nth(1));
    println!("processor: {}", name.unwrap_or("not named"));
    let forms: [(&str, Size); 2] = [
        ("all ranges alike", |_| (TRIES, 53)),
        ("tries and lengths cut to each range", |b| {
            (TRIES.min((1 << (b.div_ceil(2) - 1)) + 1), b.min(b.div_ceil(2) + 17))
        }),
    ];
    for (form, size) in forms {
        let (mut times, mut good) = (Vec::new(), 0);
        for _ in 0..21 {
            let (values, start) = (RANGES.map(&mut draw), Instant::now());
            good += (0..7).filter(|&r| serves(values[r], size(RANGES[r]).0, size(RANGES[r]).1)).count();
            times.push(start.elapsed().as_secs_f64());
        }
        times.sort_by(f64::total_cmp);
        let tests: u64 = RANGES.iter().map(|&b| size(b).0).sum();
        let squarings: u64 = RANGES.iter().map(|&b| 9 * size(b).0 * (size(b).1 as u64 - 1)).sum();
        println!(
            "{form}: {tests} tests, {squarings} squarings in them; {good} of 147 values served; s for a proof: least {:.3}, median of 21 {:.3}",
            times[0], times[10]
        );
        assert_eq!(good, 147);
    }
    let plain = |m: u64| (3..).step_by(2).take_while(|d| d * d <= m).all(|d| !m.is_multiple_of(d));
    assert!((1..1 << 20).step_by(4).all(|m| (Modulo::new(m).prime(53) != 0) == plain(m)));
    // The least composite that passes the first eight bases.
    assert_eq!(Modulo::new(10_670_053 * 32_010_157).prime(53), 0);
    let ends = [1, 5, 9, 13, 17, 25, (1 << 72) - 3, ((1 << 36) - 1) * ((1 << 36) - 1)];
    assert!(ends.iter().all(|&n| serves(n, TRIES, 53)));
    let few = (0..200).filter(|_| serves(draw(72), 8, 53)).count();
    let small: Vec<u128> = (0..1000).map(|x| 4 * x + 1).filter(|&n| !serves(n, 33, 12)).collect();
    println!(
        "controls: eight tries serve {few} of 200 values of 72 bits; values below 4,000 with no prime: {small:?}"
    );
    assert!(few < 150 && small.contains(&85));
}
