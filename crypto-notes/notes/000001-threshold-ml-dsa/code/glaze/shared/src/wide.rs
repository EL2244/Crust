//! Signed integers of 256 bits, exact products in the ring Z[X]/(X^256 + 1), and division by public numbers. No branch,
//! index or division depends on a value.
use core::hint::black_box;
use glaze::fixed;

/// Degree of the ring.
const N: usize = 256;

/// A signed integer in four words, from the lowest.
#[derive(Clone, Copy)]
pub struct Wide([u64; 4]);

/// All ones if x is negative, else zero.
pub fn negative(x: i128) -> u64 {
    black_box((x >> 127) as u64)
}

/// a where the mask is all ones, b where it is zero.
pub fn pick(mask: u64, a: i128, b: i128) -> i128 {
    let low = b as u64 ^ (mask & (a as u64 ^ b as u64));
    let high = (b >> 64) as u64 ^ (mask & ((a >> 64) as u64 ^ (b >> 64) as u64));
    ((high as u128) << 64 | low as u128) as i128
}

/// The larger of a and b, for values below 2^126 in size.
pub fn larger(a: i128, b: i128) -> i128 {
    pick(negative(a - b), b, a)
}

impl Wide {
    /// Zero.
    pub const ZERO: Wide = Wide([0; 4]);

    /// x.
    pub fn of(x: i128) -> Wide {
        let sign = (x >> 127) as u64;
        Wide([x as u64, (x >> 64) as u64, sign, sign])
    }

    /// a b: the product of the two's complements, less 2^128 b if a is negative and 2^128 a if b is.
    pub fn product(a: i128, b: i128) -> Wide {
        let (hi, lo) = fixed::wide_mul(a as u128, b as u128);
        let hi =
            hi.wrapping_sub(pick(negative(a), b, 0) as u128).wrapping_sub(pick(negative(b), a, 0) as u128);
        Wide([lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64])
    }

    /// The sum, modulo 2^256.
    pub fn plus(self, b: Wide) -> Wide {
        let (mut out, mut carry) = ([0u64; 4], 0u128);
        for i in 0..4 {
            let t = self.0[i] as u128 + b.0[i] as u128 + carry;
            out[i] = t as u64;
            carry = t >> 64;
        }
        Wide(out)
    }

    /// The difference, modulo 2^256.
    pub fn minus(self, b: Wide) -> Wide {
        self.plus(Wide([!b.0[0], !b.0[1], !b.0[2], !b.0[3]])).plus(Wide([1, 0, 0, 0]))
    }

    /// Times 2^n, modulo 2^256, for n below 256.
    pub fn up(self, n: u32) -> Wide {
        let (words, bits) = ((n / 64) as usize, n % 64);
        let mut out = [0u64; 4];
        for i in words..4 {
            out[i] = self.0[i - words] << bits;
            if i > words && bits > 0 {
                out[i] |= self.0[i - words - 1] >> (64 - bits);
            }
        }
        Wide(out)
    }

    /// The quotient by 2^n, rounded down, for n from 1 to 191. It must lie below 2^127 in size.
    pub fn down(self, n: u32) -> i128 {
        let (words, bits) = ((n / 64) as usize, n % 64);
        let sign = ((self.0[3] as i64) >> 63) as u64;
        let long = [self.0[0], self.0[1], self.0[2], self.0[3], sign];
        let mut out = [0u64; 2];
        for i in 0..2 {
            out[i] = long[words + i] >> bits;
            if bits > 0 {
                out[i] |= long[words + i + 1] << (64 - bits);
            }
        }
        ((out[1] as u128) << 64 | out[0] as u128) as i128
    }

    /// The high and the low half.
    pub fn halves(self) -> (u128, u128) {
        ((self.0[3] as u128) << 64 | self.0[2] as u128, (self.0[1] as u128) << 64 | self.0[0] as u128)
    }

    /// The quotient by d, rounded down, for d from 1 to 2^128 - 1 and a value that is not negative, with a quotient
    /// below 2^127.
    pub fn over(self, d: u128) -> i128 {
        let (hi, lo) = self.halves();
        fixed::wide_div(hi, lo, d) as i128
    }

    /// The integer square root of a value that is not negative and lies below 2^254.
    pub fn root(self) -> i128 {
        let (hi, lo) = self.halves();
        fixed::isqrt_wide(hi, lo) as i128
    }
}

/// A public divisor from 2 to 2^62, for dividends below 2^124 in size.
#[derive(Clone, Copy)]
pub struct Divisor {
    d: u128,
    /// 2^128 / d, rounded down or less one.
    inverse: u128,
    /// How many times d is added to lift each dividend above zero.
    lift: u128,
}

impl Divisor {
    /// For the divisor d.
    pub fn new(d: u64) -> Divisor {
        assert!(2 <= d && d <= 1 << 62);
        let d = d as u128;
        Divisor { d, inverse: u128::MAX / d, lift: (1 << 124) / d + 1 }
    }

    /// The quotient, rounded down, and the remainder.
    pub fn divide(&self, x: i128) -> (i128, i128) {
        let u = (x as u128).wrapping_add(self.lift.wrapping_mul(self.d));
        // u lies below 2^126, so the estimate falls short by one at most.
        let q = fixed::wide_mul(u, self.inverse).0;
        let r = u.wrapping_sub(q.wrapping_mul(self.d)) as u64;
        let more = !black_box((r.wrapping_sub(self.d as u64) as i64 >> 63) as u64);
        let q = q.wrapping_add((more & 1) as u128).wrapping_sub(self.lift);
        (q as i128, r.wrapping_sub(more & self.d as u64) as i128)
    }
}

/// (-b, b) in a row, turned so that coefficient k of a b is the sum over i of a_i times entry 255 - k + i.
fn turned(b: &[i64; N]) -> [i64; 2 * N] {
    let mut out = [0i64; 2 * N];
    for j in 0..N {
        out[N - 1 - j] = b[j];
        out[2 * N - 1 - j] = -b[j];
    }
    out
}

/// Adds a b to out, for coefficients below 2^31 in size and sums below 2^63.
pub fn add_small(a: &[i64; N], b: &[i64; N], out: &mut [i64; N]) {
    let mut t = turned(b);
    for k in 0..N {
        let row = &t[N - 1 - k..2 * N - 1 - k];
        let mut sum = 0i64;
        for i in 0..N {
            sum = sum.wrapping_add((a[i] as i32 as i64).wrapping_mul(row[i] as i32 as i64));
        }
        out[k] = out[k].wrapping_add(sum);
    }
    zeroize::Zeroize::zeroize(&mut t);
}

/// Bits of the low part of a long coefficient.
const HALF: u32 = 58;

/// The low 58 bits and the rest of each coefficient.
fn parts(a: &[i128]) -> [[i64; N]; 2] {
    let mut out = [[0i64; N]; 2];
    for i in 0..N {
        out[0][i] = (a[i] & ((1 << HALF) - 1)) as i64;
        out[1][i] = (a[i] >> HALF) as i64;
    }
    out
}

/// The product a b for a self-adjoint a and coefficients at most 2^116 in size. Such an a is a_0 plus the sum of
/// a_t (X^t + X^-t) for t from 1 to 127, so each a_t meets a sum of two entries of b. Sums of parts stay below 2^126.
pub fn long(a: &[i128], b: &[i128]) -> Vec<Wide> {
    let (mut a, mut b) = (parts(a), parts(b));
    // (-b, b, -b) from place 128 of the first to place 127 of the last.
    let mut t = [[0i64; 2 * N]; 2];
    for p in 0..2 {
        for j in 0..N {
            t[p][N / 2 + j] = b[p][j];
            t[p][(3 * N / 2 + j) % (2 * N)] = -b[p][j];
        }
    }
    let mut out = Vec::with_capacity(N);
    for k in 0..N {
        let (low, high) = (&t[0][k..k + N], &t[1][k..k + N]);
        let (a0, a1, b0, b1) = (a[0][0] as i128, a[1][0] as i128, low[N / 2] as i128, high[N / 2] as i128);
        let (mut s0, mut s2) = (a0.wrapping_mul(b0), a1.wrapping_mul(b1));
        let mut s1 = a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0));
        for i in 1..N / 2 {
            let (a0, a1) = (a[0][i] as i128, a[1][i] as i128);
            let b0 = low[N / 2 - i].wrapping_add(low[N / 2 + i]) as i128;
            let b1 = high[N / 2 - i].wrapping_add(high[N / 2 + i]) as i128;
            s0 = s0.wrapping_add(a0.wrapping_mul(b0));
            s1 = s1.wrapping_add(a0.wrapping_mul(b1)).wrapping_add(a1.wrapping_mul(b0));
            s2 = s2.wrapping_add(a1.wrapping_mul(b1));
        }
        out.push(Wide::of(s0).plus(Wide::of(s1).up(HALF)).plus(Wide::of(s2).up(2 * HALF)));
    }
    zeroize::Zeroize::zeroize(&mut a);
    zeroize::Zeroize::zeroize(&mut b);
    zeroize::Zeroize::zeroize(&mut t);
    out
}

/// The products of a with four polynomials at once, under the bounds of add_small. b holds their coefficients side by
/// side, as turned gives them for one.
pub fn four_small(a: &[i64; N], b: &[[i64; 4]; 2 * N], out: &mut [[i64; 4]; N]) {
    const SIDE: usize = 8;
    for k in (0..N).step_by(SIDE) {
        let (rows, mut sums) = (&b[N - SIDE - k..2 * N - 1 - k], [[0i64; 4]; SIDE]);
        for i in 0..N {
            // The barrier keeps the compiler at products of 32 bits, across the four polynomials.
            let (x, near) = (black_box([a[i]; 4]), &rows[i..i + SIDE]);
            for s in 0..SIDE {
                for p in 0..4 {
                    let product = (x[p] as i32 as i64).wrapping_mul(near[SIDE - 1 - s][p] as i32 as i64);
                    sums[s][p] = sums[s][p].wrapping_add(product);
                }
            }
        }
        out[k..k + SIDE].copy_from_slice(&sums);
    }
}

impl zeroize::Zeroize for Wide {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use glaze::draw::Draw;
    use num_bigint::BigInt;

    fn big(x: Wide) -> BigInt {
        let bytes: Vec<u8> = x.0.iter().flat_map(|w| w.to_le_bytes()).collect();
        BigInt::from_signed_bytes_le(&bytes)
    }

    fn signed(d: &mut Draw, bits: u32) -> i128 {
        ((d.u64() as u128) << 64 | d.u64() as u128) as i128 >> (127 - bits)
    }

    #[test]
    fn wide_values_match_big_integers() {
        let mut d = Draw::new("pingo/test", &[b"wide"]);
        for bits in [1, 40, 63, 64, 65, 100, 120, 126] {
            for _ in 0..50 {
                let (a, b) = (signed(&mut d, bits), signed(&mut d, 126));
                let p = Wide::product(a, b);
                assert_eq!(big(p), BigInt::from(a) * b);
                assert_eq!(big(p.minus(Wide::of(b))), BigInt::from(a) * b - b);
                assert_eq!(big(Wide::of(a).up(127)), BigInt::from(a) << 127);
                for n in [bits, 128, 159, 191] {
                    assert_eq!(BigInt::from(p.down(n)), big(p) >> n);
                }
                let (x, y) = (a >> 1, b >> 1);
                assert_eq!(larger(x, y), x.max(y));
            }
        }
        for divisor in [2u64, 3, 6144, 2520 << 10, (1 << 53) + 1, 1 << 62] {
            let (by, wide) = (Divisor::new(divisor), divisor as i128);
            let edge = ((1 << 124) - 1) / wide * wide;
            let mut all = vec![0, -1, 1, wide, wide - 1, -wide, -wide - 1, edge, edge - 1, -edge, 1 - edge];
            all.extend([(1 << 124) - 1, 1 - (1 << 124)]);
            all.extend((0..500).map(|i| signed(&mut d, 1 + i % 124)));
            for x in all {
                assert_eq!(by.divide(x), (x.div_euclid(wide), x.rem_euclid(wide)), "{x} {divisor}");
            }
        }
    }

    #[test]
    fn ring_products_are_exact_at_their_bounds() {
        let mut d = Draw::new("pingo/test", &[b"ring"]);
        let exact = |a: &[i128], b: &[i128], k: usize| -> BigInt {
            (0..N).map(|i| BigInt::from(a[i]) * if i <= k { b[k - i] } else { -b[N + k - i] }).sum()
        };
        let random: Vec<i128> = (0..N).map(|_| signed(&mut d, 116)).collect();
        let adjoint = |a: &[i128]| -> Vec<i128> {
            (0..N)
                .map(|i| {
                    if i < N / 2 {
                        a[i]
                    } else if i == N / 2 {
                        0
                    } else {
                        -a[N - i]
                    }
                })
                .collect()
        };
        let (most, least) = (vec![1 << 116; N], vec![-(1 << 116); N]);
        for (a, b) in
            [(&random, &most), (&least, &vec![(1 << 116) - 1; N]), (&most, &random), (&least, &least)]
        {
            let (a, p) = (adjoint(a), long(&adjoint(a), b));
            (0..N).for_each(|k| assert_eq!(big(p[k]), exact(&a, b, k)));
        }
        let a: [i64; N] = core::array::from_fn(|_| signed(&mut d, 29) as i64);
        let (b, mut out) = ([(1 << 26) - 1; N], [5; N]);
        add_small(&a, &b, &mut out);
        let (x, y) = (a.map(i128::from), b.map(i128::from));
        (0..N).for_each(|k| assert_eq!(BigInt::from(out[k]), exact(&x, &y, k) + 5));
        let parts: [[i64; N]; 4] =
            core::array::from_fn(|_| core::array::from_fn(|_| signed(&mut d, 26) as i64));
        let (rows, mut four) = (parts.map(|p| turned(&p)), [[0; 4]; N]);
        four_small(&a, &core::array::from_fn(|j| rows.map(|r| r[j])), &mut four);
        for p in 0..4 {
            let mut one = [0; N];
            add_small(&a, &parts[p], &mut one);
            assert_eq!(four.map(|x| x[p]), one);
        }
    }
}
