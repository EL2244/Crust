//! The verdict on bounds, the window, the ranges, the weights on Gamma and the constant of the statistic, against
//! the values that Lean prints in fhe/vectors/last-stage.txt. The tests of graupel-fhe check that file's digests.
use graupel::assembled::{Assembled, Circuit};
use graupel::engine::Engine;
use graupel::gate::{CELLS, P4, bounds_pass, range, refused_cells};
use graupel::hash::Digest;
use graupel::pick::autocorrelation;
use graupel_fhe::ATTEMPTS;
use graupel_fhe::lock::Lock;
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, ROW, Ring};
use std::array::from_fn;

const TEXT: &str = include_str!("../../fhe/vectors/last-stage.txt");

/// The words after the name on each line that starts with it.
fn entries(name: &str) -> Vec<Vec<&'static str>> {
    TEXT.lines()
        .filter_map(|line| Some(line.strip_prefix(name)?.strip_prefix(' ')?.split(' ').collect()))
        .collect()
}

fn numbers(name: &str) -> Vec<i64> {
    entries(name)[0].iter().map(|word| word.parse().unwrap()).collect()
}

#[test]
fn the_verdict_is_that_of_lean_at_its_edges() {
    let cases = entries("verdict");
    assert!(cases.iter().any(|case| case[0] == "1") && cases.iter().any(|case| case[0] == "0"));
    for (case, k) in cases.iter().flat_map(|case| (0..ATTEMPTS).map(move |k| (case, k))) {
        // The last listed bound stands nine times. All other attempts have the bounds 0.
        let bits = |i: usize| u64::from_str_radix(&case[1 + i.min(5)][2..], 16).unwrap();
        let bound = |at: usize| if at / 14 == k { bits(at % 14) } else { 0 };
        let bounds = Vec::from_iter((0..14 * ATTEMPTS).flat_map(|at| bound(at).to_le_bytes()));
        assert_eq!(bounds_pass(&bounds), case[0] == "1", "{case:?}");
    }
}

#[test]
fn ranges_window_and_weights_are_those_of_lean() {
    let (starts, refused) = (numbers("starts"), numbers("refused"));
    for g in 0..CELLS {
        let (first, last) = (starts[g] as u64, starts.get(g + 1).map_or(P4, |&next| next as u64) - 1);
        assert_eq!([range(first), range(last)], [g; 2]);
        assert_eq!(refused_cells(first), from_fn(|i| refused[g] >> i & 1 == 1));
    }
    let (filled, found) = (numbers("filled"), autocorrelation(&from_fn(|i| i as i64 % 3 - 1)));
    assert!(filled[..ROW / 2] == found && filled[ROW / 2..] == [0; ROW / 2]);
}

/// A circuit whose ciphertexts are zero.
struct Zero;

fn zero() -> Ciphertext {
    Ciphertext { c0: vec![0; LIMBS * DEGREE].into(), c1: vec![0; LIMBS * DEGREE].into() }
}

impl Circuit for Zero {
    type Block = ();
    type Attempt = ();

    fn evaluate(&self, _: &[u16]) {}
    fn bounds(&self, _: &()) -> Vec<u8> {
        vec![]
    }
    fn digest(&self, _: &()) -> Digest {
        [0; 64]
    }
    fn nonces<'a>(&self, _: &'a ()) -> &'a [u32] {
        &[]
    }
    fn attempt(&self, _: &mut (), _: usize) {}
    fn statistic(&self, _: &(), _: &[i64; ROW], _: &[i64; ROW / 2]) -> Ciphertext {
        zero()
    }
    fn reject_bit(&self, _: &(), _: &[bool; CELLS]) -> Ciphertext {
        zero()
    }
}

#[test]
fn the_statistic_gains_the_constant_of_lean() {
    let lock = Lock::load(&mut |row| Some(from_fn(|_| vec![0; row.primes.len() * row.count]))).unwrap();
    let (ring, v) = (Ring::new(), Assembled::new(Zero, lock).statistic(&(), &[0; ROW], &[0; ROW / 2]));
    // The constant stands as three limbs of 64 bits, from the lowest up.
    let limbs = Vec::from_iter(entries("constant")[0].iter().map(|word| word.parse::<u128>().unwrap()));
    let residue = |p: u64| limbs.iter().rev().fold(0, |x, limb| ((x << 64) + limb) % u128::from(p));
    // The unit of the ring has 1 at X^0 of each row.
    let due = |j: usize| if j.is_multiple_of(ROW) { residue(PRIMES[j / DEGREE]) as u32 } else { 0 };
    assert!(ring.residues(&v.c0, DEGREE).iter().enumerate().all(|(j, &x)| x == due(j)));
    assert!(v.c1.iter().all(|&x| x == 0));
}
