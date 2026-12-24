//! The fields of the rounds whose form is fixed before a session starts. Parties and the coordinator both read them.
//! The other rounds open values of the program, and the program gives their counts.
use crate::convert::SEED;
use crate::engine::{Engine, Step};
use crate::ext::KEM_CIPHERTEXT;
use crate::labels::Echo;
use crate::layout::Layout;
use crate::parties::Side::{self, All, New, Signers};
use crate::share::{SHARE_P, SHARE_Q};
use crate::wire::{Field, Route, Vector};

pub use moulin_mpc::rounds::*;

/// The masks of the test of dealt shares mod P, and of the test mod q.
pub const TESTS_P: usize = crate::placement::DEAL_SUMS;
pub const TESTS_Q: usize = 21;
/// The values that one party deals to another: shares and the masks of their tests, mod P and mod q.
pub const DEALT_P: usize = SHARE_P + TESTS_P;
pub const DEALT_Q: usize = SHARE_Q + TESTS_Q;

fn ciphertexts() -> Field {
    Field::new(Route::Handed, &[Vector::bytes(KEM_CIPHERTEXT)])
}

fn dealt() -> Field {
    Field::new(Route::Handed, &[Vector::values(DEALT_P), Vector::values_q(DEALT_Q)])
}

/// Round 1, 2 or 3 of a batch: the upload, the joint product key, and the products.
pub fn batch_opening<E: Engine>(round: usize, layout: &Layout, signers: usize) -> Vec<Field> {
    match round {
        1 => around::<E>(vec![commitments(3)], Step::Upload, layout, signers, Vec::new()),
        2 => around::<E>(vec![toss(1)], Step::JointKey, layout, signers, Vec::new()),
        _ => around::<E>(Vec::new(), Step::Multiply, layout, signers, Vec::new()),
    }
}

/// The same in a key generation, with ML-KEM ciphertexts, dealt shares and toss 4.
pub fn keygen_opening<E: Engine>(round: usize, layout: &Layout, signers: usize) -> Vec<Field> {
    match round {
        1 => around::<E>(vec![commitments(4)], Step::Upload, layout, signers, vec![ciphertexts()]),
        2 => around::<E>(vec![toss(1)], Step::JointKey, layout, signers, vec![dealt()]),
        _ => around::<E>(vec![toss(4)], Step::Multiply, layout, signers, Vec::new()),
    }
}

/// The same in a resharing, where the new parties make toss 4 and receive the dealt shares.
pub fn reshare_opening<E: Engine>(round: usize, layout: &Layout, signers: usize) -> Vec<Field> {
    // A new party holds no Prep, whose start makes this test for all others.
    #[cfg(not(lean))]
    const {
        assert!(!E::LONG, "a resharing does not take the long engine")
    };
    match round {
        1 => {
            let before = vec![commitments(1).between(New, All), commitments(3)];
            let after = vec![ciphertexts().between(Signers, New), ciphertexts().between(New, All)];
            around::<E>(before, Step::Upload, layout, signers, after)
        }
        2 => {
            let before = vec![toss(1).between(All, All).with_new_entry(&[])];
            around::<E>(before, Step::JointKey, layout, signers, vec![dealt().between(Signers, New)])
        }
        _ => around::<E>(vec![toss(4).between(New, All)], Step::Multiply, layout, signers, Vec::new()),
    }
}

/// The test of dealt shares mod P: six opened sums, each receiver's six values, and the program's other openings.
pub fn deal_test(receivers: Side, others: usize) -> Vec<Field> {
    let listed = Field::new(Route::Listed, &[Vector::values(TESTS_P)]).between(receivers, All);
    vec![Field::values(TESTS_P).between(Signers, All), listed, Field::values(others)]
}

/// Each receiver's values for the test of dealt shares mod q.
pub fn listed_mod_q(receivers: Side) -> Field {
    Field::new(Route::Listed, &[Vector::values_q(TESTS_Q)]).between(receivers, All)
}

/// A resharing's loading of the key, with the conversion's masked values after it.
pub fn loading() -> Field {
    opened_to_all(SHARE_P + DEALT_Q)
}

/// The twelve values of the seed sd.
pub fn seed() -> Field {
    opened_to_all(SEED)
}

/// A resharing's sums for the test mod q, with the echo by which the signers vouch for the seed to the new parties.
pub fn conversion_sums() -> Vec<Field> {
    vec![opened_to_all(TESTS_Q), empty_echo(Echo::Weights, Signers, New)]
}

/// The echo by which the signers pass the next CRS seed on.
pub fn handed() -> Field {
    Field::new(Route::Echo(Echo::Handed), &[Vector::bytes(64)]).between(Signers, New)
}

/// The last echo, among the parties that have stored their shares.
pub fn stored(group: Side) -> Vec<Field> {
    vec![empty_echo(Echo::Stored, group, group)]
}
