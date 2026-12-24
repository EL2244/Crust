//! The two routes of the rounds of a packed batch. In the pack route, which follows the deal by corrections
//! (section 2 of the packed form), each dealer sends the coordinator its corrections and the offsets of its
//! full-degree masks, and the coordinator sends each party of S its sums. In the give route, which follows
//! PackedReveal and Return (section 3 of the packed form), each party of S sends its revealed values less
//! their full-degree masks, and the coordinator returns to each party its own shares, with values in clear in
//! the common part. The forms differ from party to party, so a field of either route carries them ready made.
use core::fmt;
use std::sync::Arc;

use crate::End;
use crate::field::Fp;
use crate::packed::deal::{Decoded, PackedDeals, sums_part};
use crate::packed::given::{Gives, gave};
use crate::packed::reveal::Reveal;
use crate::wire::{Field, Vector, read_values, write_values};

/// What a field of the pack or give route carries beyond the fields of an unpacked batch. The lists are
/// indexed by position in S.
#[derive(Clone, Default)]
pub struct Packing {
    /// The form of each party's entry: its corrections and mask offsets in the pack route, and the values of
    /// all reveals in the give route.
    pub sent: Vec<Vec<Vector>>,
    /// The form of each party's private part of the reply: its sums in the pack route, and its returned
    /// shares in the give route.
    pub private: Vec<Vec<Vector>>,
    /// The form of the values in clear that the give route puts into the common part. The pack route puts
    /// nothing there.
    pub common: Vec<Vector>,
    /// The packing factor, the number of slots.
    pub k: usize,
    /// The deals of a pack field, whose corrections and offsets the coordinator sums.
    pub deals: Option<Arc<PackedDeals>>,
    /// The reveals of a give field, in the order of their values.
    pub reveals: Vec<Reveal>,
    /// The weights that read the slots and the tables of returned shares, which the coordinator forms once
    /// for each batch. Only the coordinator's copy of a give field holds them.
    pub gives: Option<Arc<Gives>>,
}

/// Shows the forms and the reveals, but of the deals and the coordinator's tables only whether the field
/// holds them.
impl fmt::Debug for Packing {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.debug_struct("Packing")
            .field("sent", &self.sent)
            .field("private", &self.private)
            .field("common", &self.common)
            .field("k", &self.k)
            .field("deals", &self.deals.is_some())
            .field("shows", &self.reveals)
            .field("gives", &self.gives.is_some())
            .finish()
    }
}

/// The form of this position's part in one of the lists, or an empty form for a position past their end.
pub fn at(forms: &[Vec<Vector>], place: usize) -> Vec<Vector> {
    if place < forms.len() { forms[place].clone() } else { Vec::new() }
}

/// The coordinator's reply to a pack field whose entries it decoded as they were received. It equals the
/// reply that the coordinator would form from the complete entries. Each party's sums go into its private
/// part, and the returned list holds the summed offsets that the coordinator keeps.
pub fn reply_decoded(deals: &PackedDeals, dealt: &Decoded, private: &mut [Vec<u8>]) -> Vec<Vec<u8>> {
    let (sums, told) = sums_part(deals, dealt, 0, 1);
    for place in 0..sums.len() {
        private[place].extend_from_slice(&sums[place]);
    }
    vec![write_values(&told)]
}

/// The coordinator's reply to a give field whose values it folded into their slots as they were received. It
/// equals the reply that the coordinator would form from the complete entries. `own` holds the summed mask
/// offsets that the dealers sent. The values in clear go into the common part and each party's returned
/// shares into its private part.
pub fn reply_read(
    field: &Field,
    gives: &Gives,
    read: Vec<Fp>,
    own: &[u8],
    common: &mut Vec<u8>,
    private: &mut [Vec<u8>],
) -> Result<Vec<Vec<u8>>, End> {
    let told: Vec<Fp> = read_values(own);
    let (clear, given, held) = gave(gives, &field.packing.reveals, &told, read)?;
    common.extend_from_slice(&clear);
    for place in 0..given.len() {
        private[place].extend_from_slice(&given[place]);
    }
    Ok(held)
}

/// Recomputes, for a replay, the sums of a pack field whose entries were decoded as they were received.
pub fn sums_again_decoded(deals: &PackedDeals, dealt: &Decoded, private: &mut [Vec<u8>]) {
    let (sums, _) = sums_part(deals, dealt, 0, 1);
    for place in 0..sums.len() {
        private[place].extend_from_slice(&sums[place]);
    }
}
