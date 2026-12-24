//! The commit point of a packed batch (section 6 of the packed form). Each party of S sends the echo
//! "committed" to the signers W alone. A helper sends it as its last message and ends, and the signers go on
//! from the key's entry as a plain batch among W.
use crate::quorum::{Quorum, Side};
use crate::rounds;
use crate::task::Kind;
use crate::wire::{Field, Name};

/// The fields of the echo "committed": from all of S to the signers W in a packed batch, and to all of S in a
/// plain batch.
pub fn committed(quorum: &Quorum) -> Vec<Field> {
    if quorum.kind == Kind::Packed {
        rounds::between(Name::Committed, Side::Old, Side::Signers)
    } else {
        rounds::empty(Name::Committed)
    }
}

/// Returns the quorum of the signers W, which the key's entry and the signing sessions read once a packed batch
/// has passed its commit point. It holds the first `w` parties of S, as the quorum of a plain batch on them.
pub fn kept(quorum: &Quorum) -> Quorum {
    let old = quorum.old[..quorum.w].to_vec();
    Quorum { kind: Kind::Batch, w: old.len(), old, new: 0, f: quorum.f, new_f: 0, k: 1, spare: [0; 7] }
}
