//! Sets of parties as masks, with bit i for party i. Sets of one size stand in order when their lists of members rise
//! in lexicographic order. All values here are public.

/// The binomial coefficient, or 0 if k passes n.
pub fn choose(n: usize, k: usize) -> usize {
    let mut out = (k <= n) as usize;
    for i in 0..k.min(n) {
        out = out * (n - i) / (i + 1);
    }
    out
}

/// The members, rising.
pub fn members(set: u32) -> Vec<usize> {
    let mut out = Vec::with_capacity(set.count_ones() as usize);
    for i in 0..32 {
        if set >> i & 1 == 1 {
            out.push(i);
        }
    }
    out
}

/// The subsets of k members of a set, in order.
pub fn subsets(set: u32, k: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(choose(set.count_ones() as usize, k));
    extend(set, k, 0, &mut out);
    out
}

/// Appends the subsets of k members of left, each joined with the parties in with.
fn extend(left: u32, k: usize, with: u32, out: &mut Vec<u32>) {
    if k == 0 {
        out.push(with);
    } else if left.count_ones() as usize >= k {
        let first = left & left.wrapping_neg();
        extend(left ^ first, k - 1, with | first, out);
        extend(left ^ first, k, with, out);
    }
}

/// The place of a subset among the subsets of its size of a set, in order.
pub fn rank(set: u32, subset: u32) -> usize {
    let (all, mut need, mut out) = (members(set), subset.count_ones() as usize, 0);
    for x in 0..all.len() {
        if need > 0 && subset >> all[x] & 1 == 1 {
            need -= 1;
        } else if need > 0 {
            out += choose(all.len() - x - 1, need - 1);
        }
    }
    out
}

/// All of n parties.
pub fn all(n: usize) -> u32 {
    (1 << n) - 1
}

/// The groups of h among n parties that hold i, in order.
pub fn holders(n: usize, h: usize, i: usize) -> Vec<u32> {
    let mut out = subsets(all(n) ^ 1 << i, h - 1);
    for x in 0..out.len() {
        out[x] |= 1 << i;
    }
    out
}

/// The greatest common divisor.
pub fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The windows of a set: itself if it has at most h members, else the runs of h members in cyclic order that start at
/// each multiple of gcd(z, h).
pub fn windows(set: u32, h: usize) -> Vec<u32> {
    let list = members(set);
    let z = list.len();
    if z <= h {
        return vec![set];
    }
    let step = gcd(z, h);
    let mut out = Vec::with_capacity(z / step);
    for w in 0..z / step {
        let mut run = 0;
        for x in 0..h {
            run |= 1 << list[(w * step + x) % z];
        }
        out.push(run);
    }
    out
}

/// The count lowest members of a set, if it has so many.
fn lowest(set: u32, count: usize) -> Option<u32> {
    let (mut out, mut left) = (0, set);
    for _ in 0..count {
        out |= left & left.wrapping_neg();
        left &= left.wrapping_sub(1);
    }
    if out.count_ones() as usize == count { Some(out) } else { None }
}

/// The first set of z among n parties that has a window with both i and j, and its first such window. Whether a set
/// has one depends on the counts of its members below, between and above the two alone.
pub fn first_with(n: usize, h: usize, z: usize, i: usize, j: usize) -> Option<(u32, u32)> {
    let (low, high, both) = (i.min(j), i.max(j), 1u32 << i | 1 << j);
    let (below, between) = (all(low), all(high) ^ all(low + 1));
    let (above, mut best): (u32, Option<(u32, u32)>) = (all(n) ^ all(high + 1), None);
    for a in 0..z - 1 {
        for b in 0..z - 1 - a {
            let parts = (lowest(below, a), lowest(between, b), lowest(above, z - 2 - a - b));
            if let (Some(x), Some(y), Some(w)) = parts {
                let set = both | x | y | w;
                let (list, mut found) = (windows(set, h), 0);
                for back in 0..list.len() {
                    if list[list.len() - 1 - back] & both == both {
                        found = list[list.len() - 1 - back];
                    }
                }
                let earlier = match best {
                    Some((other, _)) => set >> (set ^ other).trailing_zeros() & 1 == 1,
                    None => true,
                };
                if found != 0 && earlier {
                    best = Some((set, found));
                }
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subsets_stand_in_order_at_their_ranks() {
        let set = 0b10_1101_1011;
        for k in 0..5 {
            let list = subsets(set, k);
            assert!(list.len() == choose(7, k) && list.iter().map(|&s| members(s)).is_sorted());
            assert!(list.iter().enumerate().all(|(x, &s)| rank(set, s) == x && s & !set == 0));
        }
        assert!(holders(10, 3, 4).iter().map(|&s| members(s)).is_sorted() && choose(24, 8) == 735_471);
    }

    #[test]
    fn windows_cover_each_member_alike() {
        for (h, z) in (2..6).flat_map(|h| (1..10).map(move |z| (h, z))) {
            let (list, step) = (windows(all(z) << 3, h), gcd(z, h));
            let (count, each) = if z <= h { (1, 1) } else { (z / step, h / step) };
            assert!(
                list.len() == count
                    && (3..z + 3).all(|i| list.iter().filter(|w| *w >> i & 1 == 1).count() == each)
            );
        }
        assert_eq!(windows(0b1111, 3), [0b0111, 0b1110, 0b1101, 0b1011]);
        assert_eq!(windows(0b11_1111, 3), [0b111, 0b11_1000]);
    }

    #[test]
    fn the_first_set_with_a_pair_is_that_of_a_search() {
        let mut none = 0;
        for (h, z) in (2..5).flat_map(|h| (2..8).map(move |z| (h, z))) {
            for (i, j) in (0..11).flat_map(|i| (0..i).map(move |j| (i, j))) {
                let both = 1 << i | 1 << j;
                let has = |s: u32| windows(s, h).into_iter().find(|w| w & both == both).map(|w| (s, w));
                let want = subsets(all(11), z).into_iter().find_map(has);
                assert!(first_with(11, h, z, i, j) == want && first_with(11, h, z, j, i) == want);
                none += want.is_none() as usize;
            }
        }
        assert!(none > 0);
    }
}
