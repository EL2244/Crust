//! A reply of one round that has passed the tests Test::OwnEntry, Test::Encoding and Test::EchoTag, read
//! field by field. Each call takes the number of a field in its round, so that a run reads only what it needs
//! and holds no borrow of the reply between rounds.

use std::sync::Arc;

use super::Reply;
use crate::field::Scalar;
use crate::hash::{Digest, hash};
use crate::quorum::Quorum;
use crate::wire::{Field, Route, TAG, len, read_values};

/// A reply that has passed the tests Test::OwnEntry, Test::Encoding and Test::EchoTag, with the fields of its
/// round.
pub struct Received {
    fields: Vec<Field>,
    reply: Reply,
    held: Vec<Vec<Vec<u8>>>,
    place: usize,
    quorum: Arc<Quorum>,
}

impl Received {
    /// The view of a round that the coordinator itself follows: the common part, and what it alone holds of
    /// each field.
    pub fn of_coordinator(
        fields: Vec<Field>,
        common: Arc<Vec<u8>>,
        held: Vec<Vec<Vec<u8>>>,
        quorum: Arc<Quorum>,
    ) -> Self {
        let held = each_field(held, fields.len());
        Self { fields, reply: Reply { common, ..Reply::default() }, held, place: 0, quorum }
    }

    /// A reply as the party at this place reads it.
    pub fn at(fields: Vec<Field>, reply: Reply, place: usize, quorum: Arc<Quorum>) -> Self {
        let held = each_field(Vec::new(), fields.len());
        Self { fields, reply, held, place, quorum }
    }

    /// The transcript hash after it takes in the common part of this reply.
    pub fn digest(&self, before: &Digest) -> Digest {
        hash("view", &[before, &self.reply.common])
    }

    /// The number of fields in the round.
    pub fn count(&self) -> usize {
        self.fields.len()
    }

    /// The parties of the run.
    pub fn quorum(&self) -> &Quorum {
        &self.quorum
    }

    /// Field number `i`.
    pub fn field(&self, i: usize) -> &Field {
        &self.fields[i]
    }

    /// The bytes of the common part that field number `i` fills. The length of the whole has already been
    /// tested.
    pub fn common(&self, i: usize) -> &[u8] {
        let (mut start, mut j) = (0, 0);
        while j < i {
            start += len(&self.fields[j].common_in(&self.quorum));
            j += 1;
        }
        &self.reply.common[start..][..len(&self.fields[i].common_in(&self.quorum))]
    }

    /// The bytes of the private part that field number `i` fills for this party. The coordinator holds no
    /// private part, so every field then gives an empty slice.
    pub fn private(&self, i: usize) -> &[u8] {
        let private = &self.reply.private[..];
        let (mut start, mut j) = (0, 0);
        while j < i {
            let size = len(&self.fields[j].private_in(&self.quorum, self.place));
            if size <= private.len() - start {
                start += size;
            }
            j += 1;
        }
        let size = len(&self.fields[i].private_in(&self.quorum, self.place));
        if size <= private.len() - start { &private[start..start + size] } else { &private[..0] }
    }

    /// What the coordinator alone holds of field `i`: each party's entry with no tags (`Told`, `Spread`), one
    /// sum (`Kept`), the summed offsets (`Pack`) or each reveal's opened values (`Give`). A party holds none.
    pub fn held(&self, i: usize) -> &[Vec<u8>] {
        &self.held[i]
    }

    /// The listed entry of the party at this place in field number `i`.
    pub fn entry(&self, i: usize, place: usize) -> &[u8] {
        let (field, quorum) = (&self.fields[i], &*self.quorum);
        let senders = quorum.places(field.from);
        let (mut start, mut other) = (0, senders.start);
        while other < senders.end && other < place {
            start += len(field.entry_of(quorum, other));
            other += 1;
        }
        &self.common(i)[start..][..len(field.entry_of(quorum, place))]
    }

    /// The entry of the `k`-th sender, in rising places, that sends directly, deals or sends in the first
    /// round of OpenLong to this party in field number `i`.
    pub fn direct(&self, i: usize, k: usize) -> &[u8] {
        let field = &self.fields[i];
        let spread = matches!(field.route(), Route::Spread(_));
        let size = if spread { field.symbols(&self.quorum).len() } else { len(&field.entry) };
        let step = if spread { size + TAG } else { size };
        &self.private(i)[step * k..][..size]
    }

    /// The tag that the `k`-th other sender gave this party in field number `i`, which is an echo or the
    /// first round of OpenLong.
    pub fn tag(&self, i: usize, k: usize) -> &[u8] {
        let field = &self.fields[i];
        let size = if let Route::Spread(_) = field.route() { field.symbols(&self.quorum).len() } else { 0 };
        &self.private(i)[(size + TAG) * k + size..][..TAG]
    }

    /// The values in the common part of field number `i`, for a field whose common part is one vector of
    /// field elements.
    pub fn values<F: Scalar>(&self, i: usize) -> Vec<F> {
        read_values(self.common(i))
    }
}

/// Pads the coordinator's holdings with empty entries up to `count`, so that each field has one.
fn each_field(mut held: Vec<Vec<Vec<u8>>>, count: usize) -> Vec<Vec<Vec<u8>>> {
    while held.len() < count {
        held.push(Vec::new());
    }
    held
}
