//! The coverings that profiles name.
use crate::profile::Profile;
use crate::profile::Seeds;
use seed_engine::Set;
use seed_engine::family::Family;
use seed_engine::program::members;

/// The twelve lines of the affine plane of order three, with holder 3x + y at (x, y).
const PLANE: [Set; 12] = [7, 56, 73, 84, 98, 140, 146, 161, 266, 273, 292, 448];

/// Base sets of ten among 25, under PSL(2, 23) on the projective line with holder 24 fixed.
const TEN: [Set; 11] =
    [0x1bf5, 0x1ddb, 0x1e77, 0x1fa7, 0x2edd, 0x3797, 0x3eab, 0x67b3, 0x875f, 0x100_14bf, 0x100_159f];

/// a / b modulo 23, or 23 if b is zero.
fn over(a: usize, b: usize) -> usize {
    let mut out = 23;
    for y in 0..23 {
        if b != 0 && b * y % 23 == a {
            out = y;
        }
    }
    out
}

/// x to (a x + b) / (c x + d) modulo 23, where 23 stands for infinity.
fn moebius(a: usize, b: usize, c: usize, d: usize) -> Vec<usize> {
    let mut out = vec![24; 25];
    for x in 0..24 {
        let (above, below) = if x < 23 { ((a * x + b) % 23, (c * x + d) % 23) } else { (a, c) };
        out[x] = over(above, below);
    }
    out
}

/// Appends the set, unless it was seen.
fn enter(set: Set, seen: &mut [u64], out: &mut Vec<Set>) {
    if (seen[set as usize / 64] >> (set % 64)) & 1 == 0 {
        seen[set as usize / 64] |= 1 << (set % 64);
        out.push(set);
    }
}

/// The image of a set under a map of holders.
fn image(set: Set, map: &[usize]) -> Set {
    let (list, mut out) = (members(set), 0);
    for i in 0..list.len() {
        out |= 1 << map[list[i]];
    }
    out
}

/// All images of the base sets under the group that x + 1, 2x and -1/x generate, rising.
fn orbits() -> Vec<Set> {
    let maps = [moebius(1, 1, 0, 1), moebius(2, 0, 0, 1), moebius(0, 22, 1, 0)];
    let (mut seen, mut out, mut done) = (vec![0u64; 1 << 19], Vec::new(), 0);
    for i in 0..TEN.len() {
        enter(TEN[i], &mut seen, &mut out);
    }
    while done < out.len() {
        enter(image(out[done], &maps[0]), &mut seen, &mut out);
        enter(image(out[done], &maps[1]), &mut seen, &mut out);
        enter(image(out[done], &maps[2]), &mut seen, &mut out);
        done += 1;
    }
    out.sort_unstable();
    out
}

/// The covering of a profile, tested on all sets of cheaters. None for a profile on all sets.
pub fn covering(p: &Profile) -> Option<Family> {
    if p.seeds == Seeds::All {
        return None;
    }
    let sets = if p.n == 9 { PLANE.to_vec() } else { orbits() };
    Family::covering(p.n, p.cheaters, p.f, &sets)
}

/// The family for a set of signers. None unless the profile serves them.
pub fn for_signers(p: &Profile, signers: Set) -> Option<Family> {
    if p.serves(signers) { Family::for_signers(p.n, p.cheaters, p.f, signers) } else { None }
}

/// The first 32 bytes of the digest of the covering, or nothing.
pub(crate) fn digest(p: &Profile) -> Vec<u8> {
    match (p.seeds, p.n) {
        (Seeds::All, _) => Vec::new(),
        (_, 9) => LINES.to_vec(),
        _ => ORBITS.to_vec(),
    }
}

const LINES: [u8; 32] = [
    112, 44, 26, 221, 37, 217, 68, 70, 5, 120, 147, 240, 44, 104, 115, 202, 180, 17, 93, 83, 178, 118, 223,
    16, 56, 156, 241, 189, 172, 87, 140, 137,
];
const ORBITS: [u8; 32] = [
    84, 63, 203, 93, 75, 17, 48, 195, 60, 0, 47, 120, 21, 170, 225, 228, 35, 138, 225, 213, 35, 205, 152, 81,
    10, 214, 10, 15, 110, 249, 2, 239,
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Form;

    #[test]
    fn families_have_their_digests_and_sizes() {
        for (t, n, d, sizes) in [(5, 9, 3, [12, 10]), (17, 25, 10, [39_468, 24322])] {
            let p = Profile::row(Form::Three, t, n, d).unwrap();
            let (first, second) = (covering(&p).unwrap(), for_signers(&p, (1 << t) - 1).unwrap());
            assert_eq!([first.sets().len(), second.sets().len()], sizes);
            let one = Profile::row(Form::Three, 2 * d + 1, n, d).unwrap();
            assert!([one.sets(), p.sets()] == sizes && covering(&one) == Some(first.clone()));
            assert_eq!(&first.digest()[..32], digest(&p));
            assert_eq!([one.late(), p.late()], [d, (t - 1) / 2]);
        }
    }
}
