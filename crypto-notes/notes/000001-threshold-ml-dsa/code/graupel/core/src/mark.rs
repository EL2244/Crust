//! The mark as a host stores it, apart from the share. It names the group key, the committee and the party, and ends
//! with a value under the share's coin key. So the mark of another sharing, key, place or record marks nothing.
use crate::key::KeyShare;
use crate::stored::{STACK, equal};
use crate::{Abort, hash};

/// The bytes of a record's name: the hashes of group key and committee, and the party's number.
pub const NAME: usize = 64 + 64 + 1;

/// The bytes of a stored mark: the name of the record and the keyed value.
pub const BYTES: usize = NAME + 32;

/// The public name of a record. Two records clash if their names agree in key and number, or in committee and number.
pub fn name(share: &KeyShare) -> [u8; NAME] {
    let mut out = [share.party(); NAME];
    out[..64].copy_from_slice(&share.group().id());
    out[64..128].copy_from_slice(share.committee());
    out
}

fn named(share: &KeyShare) -> [u8; BYTES] {
    let (mut out, key) = ([0; BYTES], share.group().id());
    out[..NAME].copy_from_slice(&name(share));
    out[NAME..].copy_from_slice(&hash::mark(&share.coin_key()[..], &key, share.committee(), share.party()));
    out
}

/// The bytes to store once the share is marked.
pub fn to_store(share: &KeyShare) -> Result<[u8; BYTES], Abort> {
    ct::wiped!(STACK, { if share.marked() { Ok(named(share)) } else { Err(Abort::NotMarked) } })
}

/// Marks a share after its load, if the stored bytes are those of this record.
pub fn restore(share: &mut KeyShare, stored: &[u8]) -> Result<(), Abort> {
    ct::wiped!(STACK, {
        if !equal(stored, &named(share)) {
            return Err(Abort::NotMarked);
        }
        share.set_mark();
        Ok(())
    })
}
