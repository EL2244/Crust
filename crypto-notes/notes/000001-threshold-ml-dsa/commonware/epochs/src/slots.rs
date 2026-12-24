//! The record of the key store, as plain bytes, and the rules by which keys move and are erased.

use chain_core::bytes::{get_u64, same};
use chain_core::header::Header;
use chain_core::{DIGEST, Digest};
use chain_scheme::{Backend, VoteKey};

/// The public half of the key that `seed` gives.
pub(crate) fn public<B: Backend>(seed: &[u8; 32]) -> VoteKey {
    let key = B::generate(seed).1;
    ct::open_slice(&key);
    VoteKey::new(key)
}

/// The three keys that a validator may hold.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    /// The key that the committee in office lists.
    Running = 0,
    /// The key posted, or to be posted, for the next term.
    Next = 1,
    /// A key handed to the members for a change, or listed in genesis.
    Offered = 2,
}

/// Each slot is a flag and two secrets. Then come the domain in which the next key was drawn, a flag that
/// the running key may have voted in the term in office, the height of that term's turn, a counter,
/// the number after the newest epoch with a record of votes, and a flag that the offered key has
/// signed a ready mark in that term.
pub(crate) const RECORD: usize = MARKED + 1;
pub(crate) const SLOT: usize = 65;
const DRAWN: usize = 3 * SLOT;
const USED: usize = DRAWN + DIGEST;
const SINCE: usize = USED + 1;
const COUNT: usize = SINCE + 8;
const VOTED: usize = COUNT + 8;
const MARKED: usize = VOTED + 8;

/// The record.
pub(crate) type Record = [u8; RECORD];

fn byte(record: &Record, at: usize) -> u8 {
    record.as_slice()[at]
}

fn set_byte(record: &mut Record, at: usize, value: u8) {
    record.as_mut_slice()[at] = value;
}

/// Where a slot begins.
pub(crate) fn place(slot: Slot) -> usize {
    match slot {
        Slot::Running => 0,
        Slot::Next => SLOT,
        Slot::Offered => 2 * SLOT,
    }
}

/// Whether the slot holds a key.
pub(crate) fn holds(record: &Record, slot: Slot) -> bool {
    byte(record, place(slot)) == 1
}

/// Whether the slot holds the seed of this key.
fn gives<B: Backend>(record: &Record, slot: Slot, key: &VoteKey) -> bool {
    if !holds(record, slot) {
        return false;
    }
    match record[place(slot) + 1..].split_first_chunk::<32>() {
        Some((seed, _)) => public::<B>(seed) == *key,
        None => false,
    }
}

/// Whether there is such a key, and the slot holds its seed.
fn lists<B: Backend>(record: &Record, slot: Slot, listed: Option<&VoteKey>) -> bool {
    match listed {
        Some(key) => gives::<B>(record, slot, key),
        None => false,
    }
}

/// The first slot that holds the seed of this key.
pub(crate) fn find<B: Backend>(record: &Record, key: Option<&VoteKey>) -> Option<Slot> {
    if lists::<B>(record, Slot::Running, key) {
        Some(Slot::Running)
    } else if lists::<B>(record, Slot::Next, key) {
        Some(Slot::Next)
    } else if lists::<B>(record, Slot::Offered, key) {
        Some(Slot::Offered)
    } else {
        None
    }
}

/// Whether a next key is held that was drawn in the term with this domain.
pub(crate) fn drawn(record: &Record, domain: &Digest) -> bool {
    holds(record, Slot::Next) && same(&record[DRAWN..USED], domain)
}

fn put(record: &mut Record, slot: Slot, vote: &[u8; 32], service: &[u8; 32]) {
    let at = place(slot);
    set_byte(record, at, 1);
    record[at + 1..at + 33].copy_from_slice(vote);
    record[at + 33..at + SLOT].copy_from_slice(service);
}

fn erase(record: &mut Record, slot: Slot) {
    let at = place(slot);
    for i in at..at + SLOT {
        set_byte(record, i, 0);
    }
}

/// Copies a slot to the running one.
fn promote(record: &mut Record, slot: Slot) {
    let at = place(slot);
    for i in 0..SLOT {
        let moved = byte(record, at + i);
        set_byte(record, i, moved);
    }
}

fn set(record: &mut Record, at: usize, value: u64) {
    record[at..at + 8].copy_from_slice(&value.to_be_bytes());
}

/// Stores a key to offer, in place of an earlier offer.
pub(crate) fn offer(record: &mut Record, vote: &[u8; 32], service: &[u8; 32]) {
    put(record, Slot::Offered, vote, service);
}

/// Stores the next key, drawn in the term with this domain.
pub(crate) fn draw(record: &mut Record, vote: &[u8; 32], service: &[u8; 32], domain: &Digest) {
    put(record, Slot::Next, vote, service);
    record[DRAWN..USED].copy_from_slice(domain);
}

/// Settle. It gives false, and changes nothing, if the keys have reached a higher turn. Only a turn above the
/// one that they have reached clears the notes on votes and on a ready mark.
pub(crate) fn settle<B: Backend>(
    record: &mut Record,
    listed: Option<&VoteKey>,
    origin: &Header,
    enters: bool,
) -> bool {
    let reached = get_u64(record, SINCE);
    if origin.height < reached {
        return false;
    }
    if origin.height > reached {
        set_byte(record, USED, 0);
        set_byte(record, MARKED, 0);
    }
    if enters {
        set_byte(record, USED, 1);
    }
    set(record, SINCE, origin.height);
    seat::<B>(record, listed);
    if !drawn(record, &origin.digest()) {
        erase(record, Slot::Next);
    }
    true
}

/// The listed key moves to the running slot, and an earlier running key goes.
fn seat<B: Backend>(record: &mut Record, listed: Option<&VoteKey>) {
    match find::<B>(record, listed) {
        Some(Slot::Running) => {}
        Some(Slot::Next) => promote(record, Slot::Next),
        Some(Slot::Offered) => {
            promote(record, Slot::Offered);
            erase(record, Slot::Offered);
        }
        None => erase(record, Slot::Running),
    }
}

/// Erases an offered key that signed a ready mark below the turn at this height, unless that turn lists it
/// for this validator. It tells whether the record must be written.
pub(crate) fn skip<B: Backend>(record: &mut Record, listed: Option<&VoteKey>, height: u64) -> bool {
    if !marked(record) || height <= get_u64(record, SINCE) {
        return false;
    }
    let differs = if holds(record, Slot::Offered) {
        !lists::<B>(record, Slot::Offered, listed)
    } else {
        listed.is_some()
    };
    if differs {
        erase(record, Slot::Offered);
    }
    differs
}

/// Whether the offer stays: the recorded change or the committee lists it for this validator, or it signed a mark.
pub(crate) fn keeps_offer<B: Backend>(
    record: &Record,
    listed: Option<&VoteKey>,
    seated: Option<&VoteKey>,
) -> bool {
    holds(record, Slot::Offered)
        && (marked(record)
            || lists::<B>(record, Slot::Offered, listed)
            || lists::<B>(record, Slot::Offered, seated))
}

/// Whether a change lists no key for this validator, or the one that it offers.
pub(crate) fn offers<B: Backend>(record: &Record, listed: Option<&VoteKey>) -> bool {
    listed.is_none() || lists::<B>(record, Slot::Offered, listed)
}

/// Whether the offered key has signed a ready mark in the term that the keys have reached.
pub(crate) fn marked(record: &Record) -> bool {
    byte(record, MARKED) == 1
}

/// Notes that the offered key signs a ready mark.
pub(crate) fn mark(record: &mut Record) {
    set_byte(record, MARKED, 1);
}

/// The counter.
pub(crate) fn count(record: &Record) -> u64 {
    get_u64(record, COUNT)
}

/// The newest epoch in which the node was seen to hold a record of its votes.
pub(crate) fn voted(record: &Record) -> Option<u64> {
    get_u64(record, VOTED).checked_sub(1)
}

/// Sets the counter, and notes an epoch with a record of votes.
pub(crate) fn set_count(record: &mut Record, value: u64, voted: Option<u64>) {
    set(record, COUNT, value);
    if let Some(epoch) = voted {
        set(record, VOTED, epoch + 1);
    }
}

/// Erases a running key that may have voted, and the noted epoch.
pub(crate) fn forget_votes(record: &mut Record) {
    if byte(record, USED) == 1 {
        erase(record, Slot::Running);
        set_byte(record, USED, 0);
    }
    set(record, VOTED, 0);
}

/// The value to which both counters are set, if that of the chain store is neither that of the key store nor
/// one above it.
pub(crate) fn level(chain: u64, keys: u64) -> Option<u64> {
    if chain >= keys && chain - keys <= 1 { None } else { Some(chain.max(keys) + 1) }
}

/// Whether the noted epoch shows that the record of votes is lost or old, for a node that resumes epoch `at`.
pub(crate) fn lost(voted: Option<u64>, at: u64, has_votes: bool) -> bool {
    match voted {
        Some(noted) => noted > at || (noted == at && !has_votes),
        None => false,
    }
}
