//! The fields of the rounds that all sessions share: nonces, tosses, the final check and MAC checks. Parties and the
//! coordinator both read them.
use crate::commitment;
use crate::engine::{Engine, Step};
use crate::labels::Echo;
use crate::layout::Layout;
use crate::parties::Side::{self, All, Signers};
use crate::wire::{Field, Route, Vector};

/// The bytes of a check share: three values mod P.
pub const CHECK_SHARE: usize = 17;

/// Round 0: the nonces of all parties of the session.
pub fn nonces(from: Side) -> Vec<Field> {
    vec![Field::new(Route::Listed, &[Vector::bytes(64)]).between(from, All)]
}

/// Each sender's commitments to its pieces of this many tosses.
pub fn commitments(count: usize) -> Field {
    let (form, mut entry) = (commitment::form(64), Vec::new());
    for _ in 0..count {
        entry.extend_from_slice(&form);
    }
    Field::new(Route::Listed, &entry)
}

/// The echo that opens a toss.
pub fn toss(number: u8) -> Field {
    Field::new(Route::Echo(Echo::Toss(number)), &commitment::opening_form())
}

/// Fields, the engine's fields of a step, and more fields.
pub fn around<E: Engine>(
    mut before: Vec<Field>,
    step: Step,
    layout: &Layout,
    signers: usize,
    mut after: Vec<Field>,
) -> Vec<Field> {
    before.append(&mut E::fields(step, layout, signers));
    before.append(&mut after);
    before
}

/// Round 0 to 4 of the final check. New parties join the last echo.
pub fn final_check<E: Engine>(round: usize, layout: &Layout, signers: usize) -> Vec<Field> {
    match round {
        0 => vec![toss(2)],
        1 => E::fields(Step::Commit, layout, signers),
        2 => vec![toss(3)],
        3 => E::fields(Step::Respond, layout, signers),
        _ => vec![empty_echo(Echo::FinalCheck, All, Signers)],
    }
}

/// An echo of an empty value, which only compares digests.
pub fn empty_echo(echo: Echo, from: Side, to: Side) -> Field {
    Field::new(Route::Echo(echo), &[]).between(from, to)
}

/// Values mod P that the signers sum and all parties read.
pub fn opened_to_all(count: usize) -> Field {
    Field::values(count).between(Signers, All)
}

/// The echo of commitments to check shares.
pub fn check_commit(echo: Echo) -> Field {
    Field::new(Route::Echo(echo), &commitment::form(CHECK_SHARE))
}

/// The echo of their openings.
pub fn check_open(echo: Echo) -> Field {
    Field::new(Route::Echo(echo), &commitment::opening_form())
}
