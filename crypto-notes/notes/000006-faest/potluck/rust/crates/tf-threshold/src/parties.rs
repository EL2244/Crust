//! Party identities.

/// The identity of a key holder or helper: its number, counted from 0, when the key was last shared.
pub type PartyId = u8;

/// The largest number of parties, helpers included.
pub const MAX_PARTIES: usize = 32;

/// A set of parties, always listed in increasing order.
///
/// When a set runs a session, party `j` of its [`Net`](tf_net::Net) is its `j`-th member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartySet(u32);

tf_core::spare!(PartySet { 0 });

impl PartySet {
    /// The set of the listed identities. Panics if one is not below [`MAX_PARTIES`].
    pub fn new(members: impl IntoIterator<Item = PartyId>) -> Self {
        let bit = |id: PartyId| 1u32.checked_shl(id.into()).expect("identity out of range");
        Self(members.into_iter().fold(0, |set, id| set | bit(id)))
    }

    /// The identities `0..parties`. Panics if there are more than [`MAX_PARTIES`].
    pub fn all(parties: usize) -> Self {
        assert!(parties <= MAX_PARTIES);
        Self::new(0..parties as PartyId)
    }

    /// The members.
    pub fn iter(self) -> impl Iterator<Item = PartyId> + Clone {
        (0..MAX_PARTIES as PartyId).filter(move |&id| self.contains(id))
    }

    /// The number of members.
    pub fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    /// Whether there are no members.
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether `id` is a member.
    pub fn contains(self, id: PartyId) -> bool {
        self.0.checked_shr(id.into()).is_some_and(|rest| rest & 1 == 1)
    }

    /// The number of members before `id`, if it is a member.
    pub fn position(self, id: PartyId) -> Option<usize> {
        self.iter().position(|member| member == id)
    }

    /// The [`position`](Self::position) in `superset` of each member.
    pub(crate) fn positions_in(self, superset: Self) -> impl Iterator<Item = usize> + Clone {
        self.iter().map(move |id| superset.position(id).expect("not a superset"))
    }

    /// Whether every member is also in `other`.
    pub fn is_subset(self, other: Self) -> bool {
        self.0 & !other.0 == 0
    }

    /// The set as a bitmap.
    pub fn to_bytes(self) -> [u8; 4] {
        self.0.to_le_bytes()
    }

    /// Inverse of [`to_bytes`](Self::to_bytes).
    pub fn from_bytes(bytes: [u8; 4]) -> Self {
        Self(u32::from_le_bytes(bytes))
    }
}
