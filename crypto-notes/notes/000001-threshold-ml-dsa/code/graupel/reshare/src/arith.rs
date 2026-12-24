//! Reduction of secret integers modulo the primes of Q, with no division on them.
use graupel::arith::{if_negative, sub_mod};

/// x modulo a prime p below 2^32 that equals 1 modulo 4, for any word x. The quotient from the reciprocal falls short
/// by at most 1, so one subtraction is left. Only p, which is public, meets a division.
#[inline(always)]
fn reduce(x: u64, p: u64) -> u64 {
    let quotient = ((x as u128).wrapping_mul((u64::MAX / p) as u128) >> 64) as u64;
    let rest = x.wrapping_sub(quotient.wrapping_mul(p)).wrapping_sub(p);
    // rest is the result less p, and its top bit says whether p must come back.
    rest.wrapping_add(if_negative(rest, p))
}

/// x modulo a prime p below 2^28 that equals 1 modulo 4, for an integer x of size below 2^90. It moves x up by 2^90,
/// reduces the two parts above and below bit 60, and takes 2^90 away again.
pub fn residue(x: i128, p: u64) -> u32 {
    let moved = (x as u128).wrapping_add(1 << 90);
    let (high, low) = ((moved >> 60) as u64, moved as u64 & ((1 << 60) - 1));
    // The high part is below 2^31, so its product with a residue and the reduced low part sum below 2^60.
    let sum = high.wrapping_mul((1 << 60) % p).wrapping_add(reduce(low, p));
    sub_mod(reduce(sum, p), ((1u128 << 90) % p as u128) as u64, p) as u32
}

#[cfg(test)]
mod tests {
    use super::residue;
    use graupel_fhe::opening::PRIMES;

    #[test]
    fn residue_equals_the_remainder() {
        let edge = (1i128 << 90) - 1;
        for p in PRIMES {
            let near = p as i128;
            let mut cases =
                vec![0, 1, -1, near, near - 1, -near, 1 - near, edge, -edge, 1 << 60, (1 << 60) - 1];
            let mut x = 0x1234_5678_9abc_def1u128;
            for _ in 0..10_000 {
                x = x.wrapping_mul(0x2545_f491_4f6c_dd1d_2545_f491_4f6c_dd1d).wrapping_add(1);
                cases.push(x as i128 >> 38);
            }
            for x in cases {
                assert_eq!(residue(x, p) as i128, x.rem_euclid(near));
            }
        }
    }
}
