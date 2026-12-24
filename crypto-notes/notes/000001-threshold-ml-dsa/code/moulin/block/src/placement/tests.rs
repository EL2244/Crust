use super::*;
use crate::suite::{Eighteen, Suite, Ten};

/// B times a vector, for the matrix B that counts the partners of each ciphertext, a square as two.
fn times(layout: &Layout, x: &[u128]) -> Vec<u128> {
    let mut out = vec![0; x.len()];
    for [j, k] in (0..layout.pairs()).map(|p| layout.pair(p)) {
        out[j] += x[k];
        out[k] += x[j];
    }
    out
}

/// Whether a positive integer vector v has B v <= bound v, for a bound in hundredths, which proves the bound on the norm.
/// The search follows v = B v / bound + 1, which settles just if the norm lies below the bound.
fn certified(layout: &Layout, bound: u128) -> bool {
    let mut v = vec![1 << 20; layout.ciphertexts()];
    for _ in 0..20_000 {
        v = times(layout, &v).iter().map(|x| (100 * x / bound + (1 << 20)).min(1 << 100)).collect();
    }
    times(layout, &v).iter().zip(&v).all(|(image, x)| 100 * image <= bound * x)
}

fn counts(placement: &Placement) -> [usize; 4] {
    let layout = placement.layout();
    [layout.ciphertexts(), layout.pairs(), layout.shown_count(), placement.copies().0.len()]
}

#[test]
fn the_block_keeps_the_caps_and_the_norm() {
    let placement = Placement::new(&Eighteen::PROFILE, Eighteen::STACKS);
    assert_eq!(counts(&placement), [652, 725, 5_805_993, 135_168]);
    assert!(certified(placement.layout(), 413) && !certified(placement.layout(), 412));
    let ones = vec![1; 652];
    assert_eq!(times(placement.layout(), &times(placement.layout(), &ones)).iter().max(), Some(&24));
    let mut pairs = Vec::from_iter((0..725).map(|p| placement.layout().pair(p)));
    pairs.sort_unstable();
    assert!(pairs.iter().all(|p| p[0] <= p[1]) && pairs.windows(2).all(|w| w[0] != w[1]));
    // Control: with one triple of copies the layout is that of the batch's rule, and its norm exceeds 4.2.
    let one = Placement::new(&Eighteen::PROFILE, 21);
    assert_eq!(counts(&one), [643, 725, 5_805_993, 33_792]);
    assert!(certified(one.layout(), 554) && !certified(one.layout(), 420));
}

/// The masks of x in each test row are paired with the copies of their own triple, at their own slots.
#[test]
fn each_attempt_meets_the_triple_of_its_stack() {
    for (profile, group) in [(Eighteen::PROFILE, Eighteen::STACKS), (Ten::PROFILE, Ten::STACKS)] {
        let placement = Placement::new(&profile, group);
        let ((copies, met), sets) = (placement.copies(), placement.rows());
        for (a, n) in (0..profile.attempts).flat_map(|a| [0, 1, 2, 1_000, 2_815].map(|n| (a, n))) {
            let (mask, at) = (sets[1 + 3 * a].mask(0, n).0 as usize, placement.first_copy(a, n));
            let copy = copies[at].0 as usize;
            assert_eq!((met[at], copy % SLOTS), (n, mask % SLOTS));
            assert_eq!(copy / SLOTS, placement.copies + 3 * ((a + 3) / 12 / group) + n % 3);
            placement.layout().product(mask, copy);
        }
    }
}
