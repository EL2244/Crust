//! The further hash functions of bound sessions, each cSHAKE256 under a label of its own.
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::wipe::Wiped;
use mldsa::Xof;

/// Bytes of a handle.
pub(crate) const HANDLE: usize = 48;

/// The secret of an offer and then its handle, from the party's lasting key, the session's name and fresh bytes.
pub(crate) fn offer(
    gid: &Digest,
    party: Party,
    key: &Key,
    name: &[u8; 16],
    fresh: &[u8; 48],
) -> Wiped<[u8; 64 + HANDLE]> {
    let x = Xof::labelled(b"rime-wider/offer").with(gid).with(&party.to_le_bytes()).with(key);
    let mut out = Wiped::new([0; 64 + HANDLE]);
    x.with(name).with(fresh).finish().squeeze(&mut out.0[..]);
    out
}

/// The token of a state, from the secret of its offer, the signer set, the handles of all signers and fresh bytes.
pub(crate) fn token(
    gid: &Digest,
    party: Party,
    secret: &Digest,
    s: Parties,
    handles: &[u8],
    fresh: &[u8; 48],
) -> Wiped<Digest> {
    let x = Xof::labelled(b"rime-wider/bound-token").with(gid).with(&party.to_le_bytes()).with(secret);
    let mut out = Wiped::new([0; 64]);
    x.with(&s.to_le_bytes()).with(handles).with(fresh).finish().squeeze(&mut out.0[..]);
    out
}

/// The name of a session, which also hashes the handles.
pub(crate) fn session(
    gid: &Digest,
    mu: &Digest,
    s: Parties,
    digests: &[u8],
    sum: &[u8],
    handles: &[u8],
) -> Digest {
    let x = Xof::labelled(b"rime-wider/bound-session").with(gid).with(mu).with(&s.to_le_bytes());
    x.with(digests).with(sum).with(handles).digest64()
}

/// The gate by which one signer tells another that it has bound the session, under the key of their pair.
pub(crate) fn gate(pair: &Key, session: &Digest, from: Party, to: Party) -> Wiped<Key> {
    let x = Xof::labelled(b"rime-wider/gate").with(pair).with(session);
    let mut out = Wiped::new([0; 32]);
    x.with(&from.to_le_bytes()).with(&to.to_le_bytes()).finish().squeeze(&mut out.0[..]);
    out
}

/// The cover that this gate lays on the seed of its receiver.
pub(crate) fn cover(session: &Digest, from: Party, to: Party, gate: &[u8]) -> Wiped<[u8; 48]> {
    let x = Xof::labelled(b"rime-wider/cover").with(session).with(&from.to_le_bytes());
    let mut out = Wiped::new([0; 48]);
    x.with(&to.to_le_bytes()).with(gate).finish().squeeze(&mut out.0[..]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// All outputs on parts of zeros, with this value in byte at of part number which.
    fn outputs(which: usize, at: usize, value: u8) -> [Vec<u8>; 5] {
        let mut parts = [[0u8; 96]; 6];
        parts[which][at] = value;
        let digest = |m: usize| -> Digest { parts[m][..64].try_into().unwrap() };
        let key = |m: usize| -> Key { parts[m][..32].try_into().unwrap() };
        let fresh = |m: usize| -> [u8; 48] { parts[m][..48].try_into().unwrap() };
        let party = |m: usize| Party::from_le_bytes([parts[m][0], parts[m][1]]);
        let set = |m: usize| Parties::from_le_bytes(parts[m][..8].try_into().unwrap());
        [
            offer(&digest(0), party(1), &key(2), &parts[3][..16].try_into().unwrap(), &fresh(4)).0.to_vec(),
            token(&digest(0), party(1), &digest(2), set(3), &parts[4], &fresh(5)).0.to_vec(),
            session(&digest(0), &digest(1), set(2), &parts[3], &parts[4], &parts[5]).to_vec(),
            gate(&key(0), &digest(1), party(2), party(3)).0.to_vec(),
            cover(&digest(0), party(1), party(2), &parts[3][..32]).0.to_vec(),
        ]
    }

    #[test]
    fn each_byte_of_each_part_counts() {
        let lengths = [
            [64, 2, 32, 16, 48, 0],
            [64, 2, 64, 8, 96, 48],
            [64, 64, 8, 96, 96, 96],
            [32, 64, 2, 2, 0, 0],
            [64, 2, 2, 32, 0, 0],
        ];
        let zero = outputs(0, 0, 0);
        for which in 0..6 {
            for at in 0..96 {
                let out = outputs(which, at, 1);
                for f in 0..5 {
                    let moved = at < lengths[f][which];
                    assert_eq!(out[f] != zero[f], moved, "function {f}, part {which}, byte {at}");
                }
            }
        }
    }
}
