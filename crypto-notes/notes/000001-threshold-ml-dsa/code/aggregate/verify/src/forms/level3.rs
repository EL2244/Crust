//! The form near category 3 (variants, section 2).

pub(crate) mod core;
pub(crate) mod opening;
pub(crate) mod rounds;
pub(crate) mod rows;
pub(crate) mod statement;
pub(crate) mod switch;
use crate::forms::one_message::Read;
use crate::systems::ED;
use crate::table::accumulator::ACC_WORDS;
use crate::table::accumulator::expand;

use crate::Check;
use crate::E;
use crate::Error;
use crate::api::Refusal;
use crate::bytes;
use crate::domains::OUTER_LEVEL;
use crate::forms::level3::core::Params;
use crate::forms::level3::core::check_outer;
use crate::pins::SystemPin;
use crate::systems::key::place_prefix;
use crate::systems::pinned::Decoded;
use crate::systems::system::System;
use crate::systems::system::parsed;
use crate::table::accumulator::Accumulator;
use crate::table::terms::Terms;
use alloc::sync::Arc;
use alloc::vec::Vec;

/// The digest words that an aggregate shows.
pub(crate) const SHOWN_WORDS: usize = 16 * (16 * 6 + 11 * 3);
/// The words between the bitmap and the proof.
pub(crate) const CARRIED_WORDS: usize = SHOWN_WORDS + ACC_WORDS;

/// A system with the evaluators of this form.
pub(crate) fn build(
    kinds: &[&[u64]],
    terms: Terms<ED>,
    with: Option<&System<ED>>,
) -> Result<System<ED>, Error> {
    let mut s = System::table_alone(terms);
    for w in kinds {
        Params::from_words(w, s.stack)?;
    }
    s.accumulator = Some(match with.and_then(|s| s.accumulator.clone()) {
        Some(accumulator) => accumulator,
        None => Arc::new(Accumulator::new(&s.terms, s.stack)?),
    });
    Ok(s)
}
/// The test of the accumulator's evaluator at loading.
pub(crate) fn test(p: &SystemPin, sys: &System<ED>) -> Option<()> {
    sys.accumulator.as_ref()?.test(&sys.terms, p.pin.key())
}

/// Builds the statement and checks the proof.
pub(crate) fn check(p: &SystemPin, chosen: &Decoded<ED>, r: &Read) -> Result<(), Refusal> {
    let (carried, proof) = bytes::acc_and_proof(r.words, 1, CARRIED_WORDS - 1)?;
    let (shown, acc) = carried.split_at_checked(SHOWN_WORDS).ok_or(Refusal::Proof(crate::Error::Length))?;
    let (sys, kinds) = chosen;
    let stmt = statement(p.pin.key(), r, &expand(sys.stack, acc), shown);
    let kind = kinds.first().copied().flatten().ok_or(Refusal::Proof(crate::Error::Length))?;
    proved(p, sys, kind, (r.class, r.header.id().words()), &stmt, &proof).map_err(|e| Refusal::Proof(e))
}

/// The payload is the bitmap, the message's words and the shown words.
fn statement(key: &[u64], r: &Read, acc: &[u64], shown: &[u64]) -> Vec<u64> {
    let payload = [r.bits, r.message.words(), shown].concat();
    crate::statement::build::statement::<ED>(
        OUTER_LEVEL,
        key,
        r.header.root(),
        &r.header.salt(),
        acc,
        &payload,
    )
}
/// The proof, then Tab at the final point and at the accumulator's point.
fn proved(
    p: &SystemPin,
    sys: &System<ED>,
    kind: usize,
    key: (u8, &[u64; 8]),
    stmt: &[u64],
    proof: &[u64],
) -> Result<(), Error> {
    let pre = crate::words(p.pin.prefix())?;
    let &(from, to) = place_prefix(&pre, p.pin.label)?.kinds.get(kind).ok_or(Error::Encoding)?;
    let k = Params::from_words(&pre[from..to], sys.stack)?;
    let st = parsed(stmt, k.acc_vars, k.payload, k.lay.sl)?;
    let fresh = check_outer(&k, sys.stack, 0, key, stmt, proof)?;
    crate::check(sys.table_value(&fresh.point)? == fresh.value, Check::MatrixClaim)?;
    sys.check_acc(&st, |_| Some(E::ZERO))
}
