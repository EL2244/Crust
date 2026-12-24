//! What a party stores: its share of the opening key, its pair keys and the public values that name the key.
use crate::fips::PK_BYTES;
use crate::hash::{self, Digest, Lasting};
use crate::pads::PAIR_KEY;
use crate::sharing::{self, SHARE_BYTES};
use crate::{Abort, MAX_PARTIES, wire};
use core::hint::black_box;
use graupel_fhe::opening::{DEGREE, Words};
use zeroize::Zeroizing;

/// The public values of one sharing of a key.
#[derive(Clone, PartialEq, Eq)]
pub struct GroupKey {
    /// The name of this sharing: the table's hash for a dealt key, and a hash of the resharing for a reshared one.
    pub handle: Digest,
    /// The threshold T.
    pub threshold: u8,
    /// The number N of parties.
    pub parties: u8,
    /// The ML-DSA-65 public key.
    pub public_key: [u8; PK_BYTES],
    /// The hash of the table of ciphertexts.
    pub table: Digest,
}

impl GroupKey {
    /// The bytes of an encoded group key.
    pub const BYTES: usize = 64 + 2 + PK_BYTES + 64;

    /// The fields in a row.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = self.handle.to_vec();
        out.push(self.threshold);
        out.push(self.parties);
        out.extend_from_slice(&self.public_key);
        out.extend_from_slice(&self.table);
        out
    }

    /// Refuses another length, and sizes outside 2 <= T <= N <= 128.
    pub fn decode(bytes: &[u8]) -> Result<Self, Abort> {
        if bytes.len() != Self::BYTES {
            return Err(Abort::Malformed);
        }
        let (threshold, parties) = (bytes[64], bytes[65]);
        if threshold < 2 || threshold > parties || parties as usize > MAX_PARTIES {
            return Err(Abort::Malformed);
        }
        let mut key = Self { handle: [0; 64], threshold, parties, public_key: [0; PK_BYTES], table: [0; 64] };
        key.handle.copy_from_slice(&bytes[..64]);
        key.public_key.copy_from_slice(&bytes[66..66 + PK_BYTES]);
        key.table.copy_from_slice(&bytes[66 + PK_BYTES..]);
        Ok(key)
    }

    /// The hash by which a task names the key.
    pub fn id(&self) -> Digest {
        hash::key_id(&self.encode())
    }
}

/// The report that a key file signs: the committee's order, its hash, the group key and the handle of the sharing that
/// this one came from (zeros for the first).
pub fn report(order: u64, committee: &Digest, group: &GroupKey, origin: &Digest) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 64 + GroupKey::BYTES + 64);
    out.extend_from_slice(&order.to_le_bytes());
    out.extend_from_slice(committee);
    out.extend_from_slice(&group.encode());
    out.extend_from_slice(origin);
    out
}

/// The bytes after the coin key: order, committee, origin and mark.
const TAIL: usize = 8 + 64 + 64 + 1;

/// The bytes of a report.
pub const REPORT_BYTES: usize = 8 + 64 + GroupKey::BYTES + 64;

/// A short secret on the heap. A move copies the pointer alone, so the one copy is wiped on drop.
pub type Held<const N: usize> = Box<Zeroizing<[u8; N]>>;

/// Copies a secret of N bytes to the heap.
pub fn held<const N: usize>(secret: &[u8]) -> Held<N> {
    let mut out = Box::new(Zeroizing::new([0; N]));
    out.copy_from_slice(secret);
    out
}

/// One party's secret state between signatures. Signing keeps no counter; only the mark changes, once.
pub struct KeyShare {
    pub(crate) group: GroupKey,
    pub(crate) party: u8,
    /// The Shamir share of the opening key, as residues.
    pub(crate) share: Words,
    /// A key for each party in turn, with zero bytes at the own place.
    pub(crate) pair_keys: Zeroizing<Vec<u8>>,
    /// The key under which all coins of a batch follow from its fresh bytes.
    pub(crate) coin_key: Held<32>,
    /// The committee's place in the order of committees of the key.
    pub(crate) order: u64,
    /// The committee's hash.
    pub(crate) committee: Digest,
    /// The handle of the sharing that this one came from, or zeros.
    pub(crate) origin: Digest,
    /// Whether each party said that it stored its share. A mark that a dealer wrote says nothing of storage.
    pub(crate) mark: bool,
}

/// 1 if all bytes are zero, and else 0.
pub fn zero(key: &[u8]) -> u16 {
    let mut set = 0;
    for b in 0..key.len() {
        set |= key[b];
    }
    (set as u16).wrapping_sub(1) >> 15
}

/// Whether the committee's hash, the coin key or a pair key is zero, as after a write or an erasure that was cut
/// short. Zeros at the end of a record cover that hash before they reach a key. The verdict is public.
fn partly_erased(share: &KeyShare) -> bool {
    let mut erased = zero(&share.committee) | zero(&share.coin_key()[..]);
    for k in 0..share.group().parties as usize {
        if k + 1 != share.party() as usize {
            erased |= zero(wire::piece(share.pair_keys(), PAIR_KEY, k));
        }
    }
    ct::open(black_box(erased) != 0)
}

impl KeyShare {
    /// A share as key generation or resharing forms it, with no mark yet. The share has 15,360 residues for each prime,
    /// and the pair keys 32 bytes for each party.
    pub fn new(
        group: GroupKey,
        party: u8,
        share: Words,
        pair_keys: Zeroizing<Vec<u8>>,
        coin_key: Held<32>,
        order: u64,
        committee: Digest,
        origin: Digest,
    ) -> Self {
        Self { group, party, share, pair_keys, coin_key, order, committee, origin, mark: false }
    }

    /// Writes the mark. Key generation and resharing call it once every other party's tag on the handle holds.
    pub fn set_mark(&mut self) {
        self.mark = true;
    }

    /// The committee's place in the order of committees of the key.
    pub fn order(&self) -> u64 {
        self.order
    }

    /// The committee's hash.
    pub fn committee(&self) -> &Digest {
        &self.committee
    }

    /// The public values.
    pub fn group(&self) -> &GroupKey {
        &self.group
    }

    /// The party's number, from 1 to N.
    pub fn party(&self) -> u8 {
        self.party
    }

    /// The share of the opening key, as residues.
    pub fn share(&self) -> &[u32] {
        &self.share
    }

    /// The keys with all parties, in a row.
    pub fn pair_keys(&self) -> &[u8] {
        &self.pair_keys
    }

    /// The key of the party's coins.
    pub fn coin_key(&self) -> &Lasting {
        &self.coin_key
    }

    /// Whether the committee confirmed the sharing or a dealer wrote the mark, which a key file needs.
    pub fn marked(&self) -> bool {
        self.mark
    }

    /// The report that a key file of this sharing signs.
    pub fn report(&self) -> Vec<u8> {
        report(self.order, &self.committee, &self.group, &self.origin)
    }

    /// The group key, the party's number, the share, the pair keys, the coin key, the order, the committee's hash, the
    /// origin and the mark in a row.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(crate::stored::STACK, {
            let mut out = Zeroizing::new(Vec::with_capacity(
                GroupKey::BYTES + 1 + SHARE_BYTES + self.pair_keys.len() + 32 + TAIL,
            ));
            out.extend_from_slice(&self.group.encode());
            out.push(self.party);
            out.extend_from_slice(&sharing::write(&self.share));
            out.extend_from_slice(&self.pair_keys);
            out.extend_from_slice(&self.coin_key[..]);
            out.extend_from_slice(&self.order.to_le_bytes());
            out.extend_from_slice(&self.committee);
            out.extend_from_slice(&self.origin);
            out.push(self.mark as u8);
            out
        })
    }

    /// Tests lengths and ranges, and refuses zero keys.
    pub fn decode(bytes: &[u8]) -> Result<Self, Abort> {
        ct::wiped!(crate::stored::STACK, {
            let share_at = GroupKey::BYTES + 1;
            if bytes.len() < share_at {
                return Err(Abort::Malformed);
            }
            let (group, party) = (GroupKey::decode(&bytes[..GroupKey::BYTES])?, bytes[GroupKey::BYTES]);
            let keys_at = share_at + SHARE_BYTES;
            if party < 1
                || party > group.parties
                || bytes.len() != keys_at + PAIR_KEY * group.parties as usize + 32 + TAIL
                || bytes[bytes.len() - 1] > 1
            {
                return Err(Abort::Malformed);
            }
            let share = sharing::read(&bytes[share_at..keys_at], DEGREE)?;
            let (coin_at, tail) = (bytes.len() - TAIL - 32, bytes.len() - TAIL);
            let mut coin_key = Box::new(Zeroizing::new([0; 32]));
            coin_key.copy_from_slice(&bytes[coin_at..tail]);
            let mut order = [0; 8];
            order.copy_from_slice(&bytes[tail..tail + 8]);
            let (mut committee, mut origin) = ([0; 64], [0; 64]);
            committee.copy_from_slice(&bytes[tail + 8..tail + 72]);
            origin.copy_from_slice(&bytes[tail + 72..tail + 136]);
            let read = Self {
                group,
                party,
                share,
                pair_keys: Zeroizing::new(bytes[keys_at..coin_at].to_vec()),
                coin_key,
                order: u64::from_le_bytes(order),
                committee,
                origin,
                mark: bytes[bytes.len() - 1] == 1,
            };
            if partly_erased(&read) { Err(Abort::Malformed) } else { Ok(read) }
        })
    }
}
