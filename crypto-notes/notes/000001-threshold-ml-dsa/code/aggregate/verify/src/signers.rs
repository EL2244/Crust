//! What an accepted aggregate shows.

use crate::api::Message;
use crate::api::Need;
use crate::header::Id;
use crate::pair_list::PairList;
use alloc::vec::Vec;

/// The indices of an accepted aggregate, with their messages and weight.
#[derive(Clone, Debug)]
pub struct Signers {
    id: Id,
    signed: Signed,
    bits: Vec<u64>,
    weight: u64,
    total: u64,
}
/// One message for all, or the message that a pair list gives each index.
#[derive(Clone, Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "a check returns few values, and a box would cost each an allocation"
)]
enum Signed {
    One(Message),
    Pairs(PairList),
}
impl PartialEq for Signers {
    /// Equal if the identifiers and the pairs are.
    fn eq(&self, o: &Self) -> bool {
        self.id == o.id && self.bits == o.bits && same(&self.signed, &o.signed)
    }
}
fn same(x: &Signed, y: &Signed) -> bool {
    match x {
        Signed::One(a) => match y {
            Signed::One(b) => a == b,
            Signed::Pairs(s) => s.messages().all_equal(a),
        },
        Signed::Pairs(a) => match y {
            Signed::One(m) => a.messages().all_equal(m),
            Signed::Pairs(b) => a == b,
        },
    }
}
impl Eq for Signers {}

impl Signers {
    pub(crate) fn new(
        id: Id,
        message: &impl AsRef<Message>,
        bits: Vec<u64>,
        weight: u64,
        total: u64,
    ) -> Self {
        Self { id, signed: Signed::One(message.as_ref().clone()), bits, weight, total }
    }
    /// The signers of a pair list, whose indices "bits" holds.
    pub(crate) fn of_pair_list(
        id: Id,
        pair_list: &PairList,
        bits: Vec<u64>,
        weight: u64,
        total: u64,
    ) -> Self {
        Self { id, signed: Signed::Pairs(pair_list.clone()), bits, weight, total }
    }
    /// The indices, rising.
    pub fn indices(&self) -> impl Iterator<Item = u32> + '_ {
        self.index_list().into_iter()
    }
    fn index_list(&self) -> Vec<u32> {
        let mut indices = Vec::new();
        for i in 0..64 * self.bits.len() {
            if self.bits[i / 64] >> (i % 64) & 1 == 1 {
                indices.push(i as u32)
            }
        }
        indices
    }
    /// The index at place i with its message.
    fn pair(&self, i: usize, index: u32) -> Option<(u32, Message)> {
        match &self.signed {
            Signed::One(m) => Some((index, m.clone())),
            Signed::Pairs(s) => Some((index, s.messages().message(i)?)),
        }
    }
    /// The indices, rising, each with the message that its key signed.
    pub fn pairs(&self) -> impl Iterator<Item = (u32, Message)> + '_ {
        self.indices().enumerate().filter_map(move |(i, index)| self.pair(i, index))
    }
    /// The sum of the signers' weights.
    pub fn weight(&self) -> u64 {
        self.weight
    }
    /// Whether the weight meets the need. It shows a quorum for one message only if all pairs hold that
    /// message.
    pub fn meets(&self, n: Need) -> bool {
        n.met(self.weight, self.total)
    }
    /// The identifier of the header under which the aggregate passed.
    pub fn id(&self) -> &Id {
        &self.id
    }
}
