//! The staircase of slots for the chains, and the network of switches that takes each chain to a slot.

/// The lengths of the runs of paired steps in one copy of the region.
pub fn runs() -> Vec<usize> {
    [(8, 9), (4, 9), (2, 9), (1, 12)].iter().flat_map(|&(n, k)| vec![n; k]).collect()
}
/// Slots with room for at least 1, 2, .. 15 steps, for a target of 2^-74 (slh-counts/plan.py), before the spare runs are spent.
const STAIR: [usize; 15] = [748, 728, 702, 672, 636, 600, 560, 518, 472, 426, 376, 324, 266, 202, 132];
/// Pairs of slots that take the first checksum digits, which are not routed.
pub const FIXED: usize = 11;

/// For each pair of slots its runs, as (copy, number of the run in the copy), as plan.py deals them.
pub fn plan(copies: usize) -> Vec<Vec<(usize, usize)>> {
    let mut room: Vec<usize> = (0..374).map(|p| STAIR.iter().filter(|x| **x > 2 * p).count()).collect();
    room.splice(0..0, [15; FIXED]);
    let (mut left, mut o, lengths) = (room.clone(), vec![vec![]; room.len()], runs());
    let mut spare = vec![];
    for n in [8, 4, 2, 1] {
        for piece in (0..copies).flat_map(|q| (0..lengths.len()).map(move |r| (q, r))).filter(|p| lengths[p.1] == n) {
            match (0..left.len()).filter(|&p| left[p] >= n).max_by_key(|&p| (left[p], p)) {
                Some(p) => {
                    left[p] -= n;
                    o[p].push(piece);
                }
                None => spare.push(piece),
            }
        }
    }
    assert!(left.iter().all(|x| *x == 0) && spare.iter().all(|p| lengths[p.1] == 1));
    for (piece, v) in spare.into_iter().zip([7, 8, 6, 9, 5, 10, 4, 11, 3, 12, 2, 13, 1, 14].iter().cycle()) {
        let p = room.iter().position(|c| c <= v).unwrap();
        room[p] += 1;
        o[p].push(piece);
    }
    o
}

/// A rearrangeable network on any number of places (Beauquier and Darrot's form of Waksman's). Appends its switches,
/// each on two places, and returns the places of its outputs.
pub fn network(at: &[usize], switches: &mut Vec<(usize, usize)>) -> Vec<usize> {
    let (n, h) = (at.len(), at.len() / 2);
    if n == 1 {
        return at.to_vec();
    }
    switches.extend((0..h).map(|i| (at[2 * i], at[2 * i + 1])));
    if n == 2 {
        return at.to_vec();
    }
    let upper: Vec<usize> = (0..h).map(|i| at[2 * i]).collect();
    let lower: Vec<usize> = (0..n - h).map(|i| at[(2 * i + 1).min(n - 1)]).collect();
    let (upper, lower) = (network(&upper, switches), network(&lower, switches));
    switches.extend((0..(n - 1) / 2).map(|i| (upper[i], lower[i])));
    (0..n).map(|i| if i % 2 == 0 && i / 2 < h { upper[i / 2] } else { lower[i / 2] }).collect()
}
/// Which switches swap, so that input i reaches output to[i].
pub fn settings(to: &[usize], swaps: &mut Vec<bool>) {
    let (n, h) = (to.len(), to.len() / 2);
    if n <= 2 {
        swaps.extend((n == 2).then(|| to[0] == 1));
        return;
    }
    let mut from = vec![0; n];
    to.iter().enumerate().for_each(|(i, &o)| from[o] = i);
    // the last output comes from the lower half; neighbours among the inputs, and among the outputs, take different halves
    let mut lower = vec![None; n];
    for first in [from[n - 1]].into_iter().chain(0..n) {
        let mut i = first;
        while lower[i].is_none() {
            lower[i] = Some(true);
            if i ^ 1 >= n {
                break;
            }
            lower[i ^ 1] = Some(false);
            i = from[to[i ^ 1] ^ 1];
        }
    }
    let low = |i: usize| lower[i].unwrap();
    swaps.extend((0..h).map(|i| low(2 * i)));
    for half in [false, true] {
        settings(&(0..n).filter(|&i| low(i) == half).map(|i| to[i] / 2).collect::<Vec<_>>(), swaps);
    }
    swaps.extend((0..(n - 1) / 2).map(|i| low(from[2 * i])));
}
