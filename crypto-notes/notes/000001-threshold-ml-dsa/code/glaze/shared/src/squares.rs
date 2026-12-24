//! Sums of squares for secret values, in a number of steps that reads no secret. To write n = 1 mod 4 as three
//! squares, try j takes y = isqrt(n) - j and walks the arc u^2 + v^2 = n - y^2 from (0, its root). An exhaustive run
//! (code/calc/variants/shared_fixed_squares.py) shows how many tries serve each range.
use core::hint::black_box;
use glaze::fixed;
use zeroize::Zeroize;

/// A range of values, and the tries that serve it.
#[derive(Clone, Copy, Debug)]
pub struct Scan {
    /// The values lie below 2^bits, for an even number of at most 34.
    pub bits: u32,
    /// The tries, at most 98.
    pub tries: usize,
}

/// For (R1): all values below 2^20.
pub const NORM: Scan = Scan { bits: 20, tries: 32 };
/// For (R5) and (R6): all values below 2^24.
pub const PAD: Scan = Scan { bits: 24, tries: 43 };
/// For (R3): all values below 2^34.
pub const RANK: Scan = Scan { bits: 34, tries: 98 };
/// For (R4): the values 4 x (h - x) + 1 of radii x within a shell that ends at h.
pub const RADIUS: Scan = Scan { bits: 34, tries: 34 };

/// Tries that walk side by side.
const LANES: usize = 16;

/// For each m below 2^26, the first (u, v) with u^2 + v^2 = m within the given steps, and all ones if there is one.
fn arcs(m: &[i32; LANES], steps: usize) -> [[i32; LANES]; 3] {
    let mut v = [0i32; LANES];
    for bit in (0..13).rev() {
        let mut past = [0i32; LANES];
        for l in 0..LANES {
            let t = v[l] | (1 << bit);
            past[l] = m[l].wrapping_sub(t.wrapping_mul(t)) >> 31;
        }
        // The compiler is kept from seeing that a mask has two values.
        black_box(&mut past);
        for l in 0..LANES {
            v[l] |= (1 << bit) & !past[l];
        }
    }
    // e = u^2 + v^2 - m, with the changes that a step of u up and a step of v down would bring. Within 5,500 steps u
    // and v stay below 2^14 in size, so nothing wraps.
    let (mut e, mut up, mut down) = ([0i32; LANES], [1i32; LANES], [0i32; LANES]);
    for l in 0..LANES {
        e[l] = v[l].wrapping_mul(v[l]).wrapping_sub(m[l]);
        down[l] = 1i32.wrapping_sub(v[l]).wrapping_sub(v[l]);
    }
    for _ in 0..steps {
        for l in 0..LANES {
            // Inside the arc u rises, outside it v falls, and on it both stay.
            let (inside, outside) = (e[l] >> 31, e[l].wrapping_neg() >> 31);
            e[l] = e[l].wrapping_add(inside & up[l]).wrapping_add(outside & down[l]);
            up[l] = up[l].wrapping_add(inside & 2);
            down[l] = down[l].wrapping_add(outside & 2);
        }
    }
    let mut out = [[0i32; LANES]; 3];
    for l in 0..LANES {
        out[0][l] = up[l] >> 1;
        out[1][l] = 1i32.wrapping_sub(down[l]) >> 1;
        out[2][l] = !((e[l] | e[l].wrapping_neg()) >> 31);
    }
    out
}

/// Three integers whose squares sum to n, for n in the range of the scan. For another n below 2^bits the sum may
/// differ, which the caller tests. Higher bits of n are not read.
pub fn three(n: u64, scan: Scan) -> [i128; 3] {
    let n = n & ((1 << scan.bits) - 1);
    let root = fixed::isqrt(n as u128) as i64;
    let (mut out, mut done) = ([0i64; 3], 0i64);
    for from in (0..scan.tries).step_by(LANES) {
        let (mut y, mut m) = ([0i64; LANES], [0i32; LANES]);
        for l in 0..LANES {
            let lower = root - (from + l) as i64;
            y[l] = lower & !black_box(lower >> 63);
            m[l] = (n as i64).wrapping_sub(y[l].wrapping_mul(y[l])) as i32;
        }
        // n - y^2 is below 2 (j + 1) 2^(bits / 2), and the arc of m reaches u = v within isqrt(m) + 1 steps.
        let last = scan.tries.min(from + LANES);
        let mut found = arcs(&m, ((2 * last) << (scan.bits / 2)).isqrt() + 1);
        for l in 0..last - from {
            let take = black_box(found[2][l] as i64 & !done);
            out[0] |= take & y[l];
            out[1] |= take & found[0][l] as i64;
            out[2] |= take & found[1][l] as i64;
            done |= take;
        }
        y.zeroize();
        m.zeroize();
        found.zeroize();
    }
    [out[0] as i128, out[1] as i128, out[2] as i128]
}

/// Four integers whose squares sum to n, for n = 1 mod 4: the even root from below, then three squares.
pub fn four(n: u64) -> [i128; 4] {
    let y = fixed::isqrt(n as u128) as u64 & !1;
    let t = three(n.wrapping_sub(y.wrapping_mul(y)), RANK);
    [y as i128, t[0], t[1], t[2]]
}

/// y_1, y_2 and z with a b = y_1^2 + y_2^2 + z, each root rounded down, for a and b below 2^100.
pub fn rest(a: u128, b: u128) -> [i128; 3] {
    let (high, low) = fixed::wide_mul(a, b);
    let y1 = fixed::isqrt_wide(high, low);
    // What is left is at most 2 y_1, so the low words give it.
    let left = low.wrapping_sub(y1.wrapping_mul(y1));
    let y2 = fixed::isqrt(left);
    [y1 as i128, y2 as i128, left.wrapping_sub(y2.wrapping_mul(y2)) as i128]
}

#[cfg(test)]
mod tests {
    use super::*;
    use glaze::draw::Draw;

    fn sum(y: &[i128]) -> i128 {
        y.iter().map(|v| v * v).sum()
    }

    /// The worst value of each range is the one that the exhaustive run names; one try fewer misses it.
    #[test]
    fn three_squares_and_the_worst_values() {
        let mut d = Draw::new("pingo/test", &[b"three"]);
        for (scan, worst) in [(NORM, 305_977u64), (PAD, 13_287_913), (RANK, 14_808_901_237)] {
            let mut all = vec![1, 5, 9, 13, (1 << scan.bits) - 3, worst];
            all.extend((0..200).map(|i| 4 * (d.u64() >> (66 - scan.bits + i % (scan.bits - 2))) + 1));
            for n in all {
                assert_eq!(sum(&three(n, scan)), n as i128, "{n}");
            }
            assert_ne!(sum(&three(worst, Scan { tries: scan.tries - 1, ..scan })), worst as i128);
        }
        for n in (1..1 << 14).step_by(4) {
            assert_eq!(sum(&three(n, NORM)), n as i128);
        }
        // 7 is no sum of three squares, so no try is taken. Higher bits are not read.
        assert_eq!(three(7, NORM), [0, 0, 0]);
        assert_eq!(three(5 | 1 << 40, RANK), three(5, RANK));
    }

    /// The values that three and four of code/calc/variants/_shared_fixed.py give.
    #[test]
    fn vector_of_squares() {
        assert_eq!((three(305_977, NORM), three(13_287_913, PAD)), ([522, 2, 183], [3603, 40, 552]));
        assert_eq!(three(4 * 64_000 * 1579 + 1, RADIUS), [20103, 76, 296]);
        assert_eq!(four(4_294_967_295 * 4_294_967_295), [4_294_967_294, 92680, 267, 530]);
        assert_eq!(four(1 << 60 | 1), [1 << 30, 1, 0, 0]);
    }

    /// Every radius of every shell. The control, 33 tries, misses a value.
    #[test]
    fn all_radii() {
        let (mut missed, mut low) = (0, 1 << 15);
        for high in crate::params::ENDS {
            for x in low..=high {
                let n = (4 * x * (high - x) + 1) as u64;
                assert_eq!(sum(&three(n, RADIUS)), n as i128, "{x} {high}");
                missed += (sum(&three(n, Scan { tries: 33, ..RADIUS })) != n as i128) as usize;
            }
            low = high - 1;
        }
        assert!(missed > 0);
    }

    #[test]
    fn four_squares_and_rests() {
        let mut d = Draw::new("pingo/test", &[b"four"]);
        let top = (1u64 << 32) - 1;
        let mut all = vec![1, top * top, 4 * (3 << 30) * (top - (3 << 30)) + 1, u64::MAX - 2];
        all.extend((0..100).map(|i| 4 * (d.u64() >> (2 + i % 62)) + 1));
        for n in all {
            assert_eq!(sum(&four(n)), n as i128, "{n}");
        }
        let big = num_bigint::BigInt::from;
        for i in 0..2000 {
            let wide = |d: &mut Draw| ((d.u64() as u128) << 64 | d.u64() as u128) >> (28 + i % 100);
            let (a, b) = (wide(&mut d), wide(&mut d));
            let [y1, y2, z] = rest(a, b);
            assert_eq!(big(y1) * y1 + big(y2) * y2 + z, big(a as i128) * big(b as i128));
            assert!(y2 * y2 <= 2 * y1 && 0 <= z && z <= 2 * y2);
        }
        assert_eq!(rest(0, 5), [0, 0, 0]);
    }
}
