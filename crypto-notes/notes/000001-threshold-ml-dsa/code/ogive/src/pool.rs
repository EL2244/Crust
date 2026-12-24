//! A pool that a party keeps: the streams of its groups, its shares, its counters and, for three signers, its kits.
use crate::Digest;
use crate::Key;
use crate::Name;
use crate::Parties;
use crate::Party;
use crate::link::Link;
use crate::wipe::Wiped;
use rime::parts::Vector;
use zeroize::Zeroize;

/// What a party keeps of a kit, for the group that it leads and then for the group that it holds: the mask, and the
/// piece of the verdict bit b_v at bit v.
#[derive(Default)]
pub(crate) struct Kit {
    pub mask: [u8; 2],
    pub bits: [u128; 2],
}
impl Zeroize for Kit {
    fn zeroize(&mut self) {
        self.mask.zeroize();
        self.bits.zeroize();
    }
}

/// A finished pool. It lives in memory, serves one set of parties, and goes by value to the party's Keeper.
pub struct Pool {
    pub(crate) gid: Digest,
    pub(crate) i: Party,
    pub(crate) pid: Digest,
    pub(crate) set: Parties,
    /// The parties of the set by place, and the own place.
    pub(crate) places: Vec<Party>,
    pub(crate) at: usize,
    /// What the streams of attempts read beside the index: the second toss, or pid among two pairs.
    pub(crate) toss: Digest,
    /// The own groups with their shares: the led group and then the held one, or the one pair.
    pub(crate) links: Vec<Link>,
    pub(crate) shares: Vec<Vector>,
    /// The number J of attempts, and the counter of Commit.
    pub(crate) attempts: u16,
    pub(crate) next: u16,
    /// Three signers: the key of the common mask, the kits and their counter.
    pub(crate) common: Wiped<Key>,
    pub(crate) kits: Wiped<Vec<Kit>>,
    pub(crate) counter: u16,
    /// Two pairs: the own link key once it is taken.
    pub(crate) link: Option<Wiped<Key>>,
    /// The public string from which the link key was taken.
    pub(crate) taken: Key,
}

impl Pool {
    /// The name of the pool in requests.
    pub fn name(&self) -> Name {
        let mut out = [0; 16];
        out.copy_from_slice(&self.pid[..16]);
        out
    }
}
