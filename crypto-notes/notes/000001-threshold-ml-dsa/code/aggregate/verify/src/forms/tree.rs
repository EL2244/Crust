//! The last steps of Verify in the tree.

use crate::api::Refusal;
use crate::bytes;
use crate::domains::OUTER_LEVEL;
use crate::forms::one_message::Read;
use crate::outer::steps::Claimed;
use crate::pins::SystemPin;
use crate::systems::ED;
use crate::systems::others::Systems;
use crate::systems::pinned::Decoded;
use alloc::vec::Vec;

/// Steps 6 to 8.
pub(crate) fn check(s: &Systems, p: &SystemPin, chosen: &Decoded<ED>, r: &Read) -> Result<(), Refusal> {
    let (a, below) = s.below(r.header).ok_or(Refusal::Unsupported)?;
    let (sys, kinds) = chosen;
    let kind = kinds.first().copied().flatten().ok_or(Refusal::Proof(crate::Error::Length))?;
    let fits = sys.params.get(kind).map(|k| k.acc_vars) == Some(a.nv as usize);
    crate::demand(fits, Refusal::Unsupported)?;
    let (acc, proof) = bytes::acc_and_proof(r.words, ED, a.nv as usize)?;
    let stmt = statement(p.pin.key(), a.key(), r, &acc);
    let id = r.header.id();
    let claimed = Claimed { class: r.class, id: id.words(), ty: 0, stmt: &stmt };
    sys.check_over(below, kind, &claimed, &proof).map_err(|e| Refusal::Proof(e))
}

/// The payload is the bitmap, the message's words, the middle system's key and the bound on levels.
pub(crate) fn statement(key: &[u64], below: &[u64], r: &Read, acc: &[u64]) -> Vec<u64> {
    let payload = [r.bits, r.message.words(), below, &[64 + 2 * u64::from(r.depth)]].concat();
    crate::statement::build::statement::<ED>(
        OUTER_LEVEL,
        key,
        r.header.root(),
        &r.header.salt(),
        acc,
        &payload,
    )
}
