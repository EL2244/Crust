//! The second commitment C2 and the final opening of the registered form.
//! It reads C2's root and its sample, then opens C1 and C2 together.
//! This follows moraine-flat-registered.md, section 3, steps 6, 7 and 13, and moraine-flat.md, section 6.
//! A claim on C2 has its slot point on an entry's number and its word point on the word within an entry.
use super::LOG_ENTRY_WORDS;
use crate::Check;
use crate::Res;
use crate::claims::BitWeights;
use crate::claims::Claim;
use crate::claims::Sample;
use crate::claims::half_claims;
use crate::link::BitClaim;
use crate::need;
use crate::opening::verify_joined;
use crate::pins::RegisteredPin;
use crate::run::Runner;
use crate::transcript::Digest;
use crate::transcript::Reader;

/// Reads C2's root, draws the sample's point `p2` and reads its value `v2` (steps 6 and 7).
pub fn sample(tr: &mut Reader, pin: &RegisteredPin) -> Res<(Digest, Sample)> {
    let root = tr.read_root()?;
    // The point has n + 6 coordinates on the entry, then 3 on the word within the entry.
    let slot = tr.draw_es(pin.log_entries());
    let word = tr.draw_es(LOG_ENTRY_WORDS);
    let value = tr.read_e()?;
    Ok((root, Sample { slot, word, value }))
}

/// Returns C2's three claims in the order of step 13.
///
/// The order is the sample, then `V_K` on the words of entries, then `V_P` on the records.
pub fn claims(sample: &Sample, entries: &BitClaim, records: &BitClaim) -> alloc::vec::Vec<Claim> {
    // The shared helper yields the sample with weights X^b first, then the claim on entries with eq weights.
    let mut claims = half_claims(entries, sample);
    claims.push(Claim {
        slot: records.slot.clone(),
        word: records.word.clone(),
        bits: BitWeights::Eq(records.bit.clone()),
        value: records.value,
    });
    claims
}

/// Runs the opening of C1 and C2 (step 13), and refuses unless it holds.
///
/// `roots` holds the roots of C1 and C2, in that order. `first` is C1's one claim, from the Boolean half.
/// `second` holds C2's three claims in the order that `claims` returns. `slots` is the count of slots in use.
pub fn verify(
    tr: &mut Reader,
    pin: &RegisteredPin,
    slots: usize,
    roots: [&Digest; 2],
    first: &Claim,
    second: &[Claim],
    run: &impl Runner,
) -> Res<()> {
    need(second.len() == 3, Check::ClassShape)?;
    verify_joined(tr, pin, slots, &[*roots[0], *roots[1]], core::slice::from_ref(first), second, run)
}
