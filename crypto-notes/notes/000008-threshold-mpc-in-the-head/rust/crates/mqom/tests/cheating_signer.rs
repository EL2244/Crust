//! Signatures whose hashes are all consistent, from a signer that breaks one rule. A changed byte
//! is caught by the last hash regardless of the rest of the verifier; these test the other
//! checks.

#[path = "support/signer.rs"]
mod signer;

use mqom::{Params, SecretKey, tree};
use signer::{Part, Signer};
use tf_core::Gf128;

const MESSAGE: &[u8] = b"message";

impl Signer {
    fn is_accepted(&self) -> bool {
        self.key.verify(MESSAGE, &self.sign(MESSAGE))
    }
}

fn signers() -> impl Iterator<Item = Signer> {
    Params::ALL.into_iter().map(|params| {
        let (key, master, salt) = (SecretKey::new(params, [0x42; 32], [7; 32]), Gf128::ONE, Gf128::new(2));
        let honest = Signer::honest(&key, tree::roots(params, salt, master), salt);
        assert_eq!(honest.sign(MESSAGE), key.sign_with(master, salt, MESSAGE));
        honest
    })
}

#[test]
fn every_bit_of_the_solution_and_of_the_values_is_constrained() {
    for honest in signers() {
        for bit in 0..256 {
            let [mut wrong_x, mut wrong_y] = [honest.clone(), honest.clone()];
            wrong_x.x[bit / 8] ^= 1 << (bit % 8);
            wrong_y.key.y[bit / 8] ^= 1 << (bit % 8);
            assert!(
                !wrong_x.is_accepted() && !wrong_y.is_accepted(),
                "{}, bit {bit}",
                honest.key.params.name()
            );
        }
    }
}

#[test]
fn the_counter_needs_all_its_zero_bits() {
    for honest in signers() {
        for bits in 0..=honest.key.params.grinding {
            let signer = Signer { zero_bits: Some(bits), ..honest.clone() };
            assert_eq!(signer.is_accepted(), bits >= honest.key.params.grinding - 1);
        }
    }
}

/// Because leaf 0's point is zero, the verifier sees only the constant terms there.
#[test]
fn an_error_passes_only_behind_one_hidden_leaf() {
    for honest in signers() {
        let tau = honest.key.params.tau;
        for e in [0, 8, tau - 3, tau - 2, tau - 1] {
            for (part, passes) in [
                (Part::Leaf(5), Some(5)),
                (Part::Correction, Some(0)),
                (Part::Answer(0), None),
                (Part::Answer(1), Some(0)),
                (Part::Level(3), None),
            ] {
                for leaf in [0, 5] {
                    let signer = Signer {
                        error: Some((e, part, Gf128::ONE)),
                        hide: Some((e, leaf)),
                        ..honest.clone()
                    };
                    assert_eq!(signer.is_accepted(), passes == Some(leaf));
                }
            }
        }
    }
}
