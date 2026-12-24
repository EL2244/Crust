//! A range [0, R] as a sum of bits: bit i has the weight floor((R + 2^i) / 2^(i + 1)). The weights sum to R, each
//! integer of the range is such a sum, and places past the length of R have the weight 0.
use core::hint::black_box;

/// The weight of bit i, for R below 2^40 and i below 40.
pub fn weight(range: u64, i: usize) -> u64 {
    (range + (1 << i)) >> (i + 1)
}

/// All ones if x is negative, else zero.
fn negative(x: i64) -> i64 {
    black_box(x >> 63)
}

/// Writes the bits of x, one for each place of out, in fixed time. It gives 0 if x lies in the range and the places
/// hold it, and another value if not. The size of x is below 2^62.
pub fn split(x: i64, range: u64, out: &mut [u8]) -> u64 {
    let mut left = x;
    for i in 0..out.len() {
        let w = weight(range, i) as i64;
        let take = !negative(left.wrapping_sub(w)) & negative(-w);
        left = left.wrapping_sub(w & take);
        out[i] = (take & 1) as u8;
    }
    left as u64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_value_of_a_range_splits_and_no_other() {
        for range in [1u64, 2, 3, 5, 31, 32, 728, 1023, 1024, 59_048] {
            let places = (64 - range.leading_zeros()) as usize;
            let mut bits = vec![0u8; places + 2];
            assert_eq!((0..places + 2).map(|i| weight(range, i)).sum::<u64>(), range);
            for x in -2..=range as i64 + 2 {
                let left = split(x, range, &mut bits);
                let sum: u64 = (0..bits.len()).map(|i| bits[i] as u64 * weight(range, i)).sum();
                assert_eq!(left == 0, 0 <= x && x <= range as i64, "{range} {x}");
                assert!(left != 0 || sum == x as u64);
            }
            // Control: one place fewer misses a value.
            let mut short = vec![0u8; places - 1];
            assert!((0..=range as i64).any(|x| split(x, range, &mut short) != 0));
        }
        let range = 4_999_999_999u64;
        let mut bits = [0u8; 33];
        for x in [0, 1, 2_499_999_999, 2_500_000_000, range as i64 - 1, range as i64] {
            assert_eq!(split(x, range, &mut bits), 0);
        }
        assert_ne!(split(range as i64 + 1, range, &mut bits), 0);
        assert_ne!(split(-1, range, &mut bits), 0);
    }
}
