//! Sets of parties as bits, listed in the lexicographic order of their members. A party reads a set that holds it by
//! its other members, renumbered from 0.

/// The largest number of parties.
const MOST: usize = 25;

const fn pascal() -> [[usize; MOST + 1]; MOST + 1] {
    let mut c = [[0; MOST + 1]; MOST + 1];
    let mut n = 0;
    while n <= MOST {
        c[n][0] = 1;
        let mut k = 1;
        while k <= n {
            c[n][k] = c[n - 1][k - 1] + c[n - 1][k];
            k += 1;
        }
        n += 1;
    }
    c
}

const PASCAL: [[usize; MOST + 1]; MOST + 1] = pascal();

/// C(n, k), for n and k up to 25.
pub fn choose(n: usize, k: usize) -> usize {
    PASCAL[n][k]
}

/// The number of members.
pub fn size(set: u32) -> usize {
    set.count_ones() as usize
}

/// All sets of count among n, in order.
pub fn subsets(n: usize, count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(choose(n, count));
    grow(n, 0, count, 0, &mut out);
    out
}

fn grow(n: usize, from: usize, left: usize, set: u32, out: &mut Vec<u32>) {
    if left == 0 {
        out.push(set);
    } else if from + left <= n {
        grow(n, from + 1, left - 1, set | 1 << from, out);
        grow(n, from + 1, left, set, out);
    }
}

/// The member of rank x mod m deals the seed of the set of m among n that stands at place x.
pub fn dealer(n: usize, holders: u32) -> usize {
    let (m, mut place) = (size(holders), 0);
    let mut left = m;
    for p in 0..n {
        if holders >> p & 1 == 1 {
            left -= 1;
        } else if left > 0 {
            place += choose(n - p - 1, left - 1);
        }
    }
    let mut rest = holders;
    for _ in 0..place % m {
        rest &= rest - 1;
    }
    rest.trailing_zeros() as usize
}

/// The set of party i and these others.
pub fn with(i: usize, others: u32) -> u32 {
    others & ((1 << i) - 1) | 1 << i | others >> i << (i + 1)
}

/// The members other than i, renumbered.
pub fn without(i: usize, set: u32) -> u32 {
    set & ((1 << i) - 1) | set >> (i + 1) << i
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sets_stand_in_order_and_dealers_take_turns() {
        assert_eq!(subsets(4, 2), [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100]);
        assert_eq!((subsets(3, 0), subsets(3, 3), choose(25, 9)), (vec![0], vec![7], 2_042_975));
        for (n, m) in [(7, 3), (10, 4), (13, 5)] {
            let all = subsets(n, m);
            for (x, &h) in all.iter().enumerate() {
                let members: Vec<usize> = (0..n).filter(|p| h >> p & 1 == 1).collect();
                assert_eq!(dealer(n, h), members[x % m]);
            }
            for i in 0..n {
                let held: Vec<u32> = all.iter().copied().filter(|h| h >> i & 1 == 1).collect();
                let others = subsets(n - 1, m - 1);
                assert!(held.iter().zip(&others).all(|(&h, &o)| with(i, o) == h && without(i, h) == o));
            }
        }
    }
}
