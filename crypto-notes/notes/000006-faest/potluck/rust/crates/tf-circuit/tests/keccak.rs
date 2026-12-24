//! SHAKE128 in the box against the plain hash.

use tf_circuit::{keccak::shake128, rounds::RoundPrice};
use tf_core::{BitMatrix, Prg, shake::Shake128};
use tf_mpc::{Abb, Input, Security, clear::Clear};
use tf_shamir::Shamir;

/// Uses a real backend, since `Clear` would not notice a step that is not F2-linear.
fn check(price: RoundPrice, instances: usize, input_bytes: [usize; 3], output_bits: usize) {
    let mut prg = Prg::new([2; 32]);
    let [prefix, secret, suffix] = input_bytes.map(|bytes| prg.matrix(instances, 8 * bytes));
    let suffix = suffix.row_bytes(0);
    let outputs = tf_net::memory::run(3, |net| {
        let value = (net.me() == 0).then_some(&secret);
        let mut abb = Shamir::new(net, Security::SemiHonest).unwrap();
        let shared = abb.input(&[Input { owner: 0, shape: (instances, secret.lanes()), value }]).unwrap();
        let output = shake128(&mut abb, price, &prefix, &shared[0], suffix, output_bits).unwrap();
        abb.open(&[&output]).unwrap().remove(0)
    });

    let mut expected = vec![0; instances * output_bits.div_ceil(8)];
    for (i, digest) in expected.chunks_mut(output_bits.div_ceil(8)).enumerate() {
        let input = [prefix.row_bytes(i), secret.row_bytes(i), suffix].concat();
        Shake128::new().absorb(&input).finish().fill(digest);
    }
    assert_eq!(outputs, vec![BitMatrix::from_bytes(instances, output_bits, &expected); 3]);
}

#[test]
fn matches_the_plain_hash() {
    for instances in [1, 8, 43, 128] {
        for input_bytes in [[20, 16, 1], [18, 16, 1], [0, 1, 0], [0, 167, 0], [100, 3, 64], [163, 4, 0]] {
            for output_bits in [1, 10, 64, 632, 1344] {
                check(RoundPrice::ZERO, instances, input_bytes, output_bits);
                check(RoundPrice::HIGH, instances, input_bytes, output_bits);
            }
        }
    }
}

#[test]
fn inputs_of_other_shapes_are_refused() {
    let accepted = |rows, [prefix, secret]: [usize; 2], suffix: usize, output_bits| {
        std::panic::catch_unwind(|| {
            let mut abb = Clear::alone([1; 32]);
            let (prefix, secret) = (BitMatrix::zero(rows, prefix), abb.random(2, secret).unwrap());
            shake128(&mut abb, RoundPrice::ZERO, &prefix, &secret, &vec![0; suffix], output_bits).unwrap()
        })
        .is_ok()
    };
    assert!(accepted(2, [8, 8], 165, 1344));
    assert!(!accepted(1, [8, 8], 1, 8) && !accepted(3, [8, 8], 1, 8));
    assert!(!accepted(2, [9, 8], 1, 8) && !accepted(2, [8, 9], 1, 8));
    assert!(!accepted(2, [8, 8], 166, 8) && !accepted(2, [8, 8], 1, 1345));
}

#[test]
fn and_count_of_h5() {
    let mut abb = Clear::alone([1; 32]);
    let labels = abb.random(624, 128).unwrap();
    shake128(&mut abb, RoundPrice::ZERO, &BitMatrix::zero(624, 160), &labels, &[5], 10).unwrap();
    let ands: u64 = abb.products.iter().map(|(&(_, length), count)| length as u64 * count).sum();
    assert_eq!(ands, 624 * 34_982);
}

/// An opening sends whole words, so bits of the state must not stay in the padding.
#[test]
fn only_the_output_bits_are_kept() {
    let mut abb = Clear::alone([1; 32]);
    let secret = abb.random(64, 128).unwrap();
    let output = shake128(&mut abb, RoundPrice::ZERO, &BitMatrix::zero(64, 0), &secret, &[], 10).unwrap();
    assert!(output.planes()[0].words().iter().all(|&word| word < 1 << 10));
}
