//! The stored form of a share: one string of fixed length, closed by a digest of all that stands before it. The digest
//! ties each piece to its place, pair key, number and public key. It stops slips of a host and faults at rest, and
//! not a writer who puts a whole false string there. The calls that read a share stand here too: its fields are
//! private, so code outside the crate reads them and changes none.
use crate::keygen::{S1_LEN, S2_LEN, SEAL, Share};
use crate::params::PK_LEN;
use mldsa::{Q, Xof};
use zeroize::{Zeroize, Zeroizing};

#[cfg(feature = "cheat")]
pub mod cheat;

/// The first byte of a stored share.
const VERSION: u8 = 1;
/// Bytes of what belongs to one held piece: its pair key, its salt and its values.
const HELD: usize = 64 + 3 * (S1_LEN + S2_LEN);
/// Where the first held piece begins.
const PIECES: usize = 2 + PK_LEN + 3 * S2_LEN + SEAL;
/// Bytes before the digest.
const BODY: usize = PIECES + 2 * HELD;
/// Bytes of a stored share.
pub const STORED_LEN: usize = BODY + 32;

/// The digest of a body.
fn digest(body: &[u8]) -> [u8; 32] {
    Xof::labelled(b"nunatak/stored-share").with(body).digest32()
}

/// The k-th party other than this one, in increasing order, for k of 0 or 1.
fn other(party: usize, k: usize) -> usize {
    if k < party { k } else { k + 1 }
}

/// Appends each value in three bytes. The result has its high bit set if a value is q or more.
fn put_values(values: &[u32], out: &mut Vec<u8>) -> u32 {
    let mut above = 0;
    for i in 0..values.len() {
        above |= (Q - 1).wrapping_sub(values[i]) | values[i];
        out.push(values[i] as u8);
        out.push((values[i] >> 8) as u8);
        out.push((values[i] >> 16) as u8);
    }
    above
}

/// Appends count values from three bytes each. The result has its high bit set if a value is q or more.
fn get_values(bytes: &[u8], at: usize, count: usize, out: &mut Vec<u32>) -> u32 {
    let mut above = 0;
    for i in 0..count {
        let from = at + 3 * i;
        let value = bytes[from] as u32 | (bytes[from + 1] as u32) << 8 | (bytes[from + 2] as u32) << 16;
        above |= (Q - 1).wrapping_sub(value);
        out.push(value);
    }
    above
}

/// Whether the number is a party's and each field has its length.
fn sized(share: &Share) -> bool {
    if share.party > 2 || share.pk.len() != PK_LEN || share.t0.len() != S2_LEN {
        return false;
    }
    let (a, b) = (other(share.party, 0), other(share.party, 1));
    share.s1[a].len() == S1_LEN
        && share.s1[b].len() == S1_LEN
        && share.s2[a].len() == S2_LEN
        && share.s2[b].len() == S2_LEN
}

/// Appends the pair key, the salt and the values of piece j.
fn put_held(share: &Share, j: usize, out: &mut Vec<u8>) -> u32 {
    out.extend_from_slice(&share.keys[j]);
    out.extend_from_slice(&share.salts[j]);
    let first = put_values(&share.s1[j], out);
    first | put_values(&share.s2[j], out)
}

/// Reads the pair key, the salt and the values of piece j from a place on.
fn get_held(bytes: &[u8], at: usize, j: usize, share: &mut Share) -> u32 {
    share.keys[j].copy_from_slice(&bytes[at..at + 32]);
    share.salts[j].copy_from_slice(&bytes[at + 32..at + 64]);
    share.s1[j] = Vec::with_capacity(S1_LEN);
    share.s2[j] = Vec::with_capacity(S2_LEN);
    let first = get_values(bytes, at + 64, S1_LEN, &mut share.s1[j]);
    first | get_values(bytes, at + 64 + 3 * S1_LEN, S2_LEN, &mut share.s2[j])
}

/// Whether the last 32 bytes are the digest of the body, with no early exit.
fn closed(bytes: &[u8]) -> bool {
    let mut due = digest(&bytes[..BODY]);
    let mut differs = 0;
    for i in 0..32 {
        differs |= due[i] ^ bytes[BODY + i];
    }
    due.zeroize();
    ct::open(differs == 0)
}

/// A share read from its stored form. It lends the share and lets nobody change it.
pub struct Loaded(Share);

impl Loaded {
    /// The share, for Party::from_share.
    pub fn share(&self) -> &Share {
        &self.0
    }
}

impl Share {
    /// The string that the caller stores, right after the run that gave the share. It holds all secrets of the share.
    /// None if a length is wrong or a value is q or more.
    pub fn encode(&self) -> Option<Zeroizing<Vec<u8>>> {
        ct::wiped!(16384, {
            if !sized(self) {
                return None;
            }
            let mut out = Zeroizing::new(Vec::with_capacity(STORED_LEN));
            out.push(VERSION);
            out.push(self.party as u8);
            out.extend_from_slice(&self.pk);
            let mut above = put_values(&self.t0, &mut out);
            out.extend_from_slice(&*self.seal);
            above |= put_held(self, other(self.party, 0), &mut out);
            above |= put_held(self, other(self.party, 1), &mut out);
            if ct::open(above >> 31) != 0 {
                return None;
            }
            let mut close = digest(&out);
            out.extend_from_slice(&close);
            close.zeroize();
            Some(out)
        })
    }

    /// The share that a stored string holds. None unless the string is one that encode gives.
    pub fn decode(bytes: &[u8]) -> Option<Loaded> {
        ct::wiped!(16384, {
            if bytes.len() != STORED_LEN || !closed(bytes) {
                return None;
            }
            let (version, party) = (ct::open(bytes[0]), ct::open(bytes[1]) as usize);
            if version != VERSION || party > 2 {
                return None;
            }
            let mut share = Share {
                party,
                keys: Box::new([[0; 32]; 3]),
                s1: [Vec::new(), Vec::new(), Vec::new()],
                s2: [Vec::new(), Vec::new(), Vec::new()],
                pk: bytes[2..2 + PK_LEN].to_vec(),
                t0: Vec::with_capacity(S2_LEN),
                salts: Box::new([[0; 32]; 3]),
                seal: Box::new([0; SEAL]),
            };
            let mut above = get_values(bytes, 2 + PK_LEN, S2_LEN, &mut share.t0);
            share.seal.copy_from_slice(&bytes[PIECES - SEAL..PIECES]);
            above |= get_held(bytes, PIECES, other(party, 0), &mut share);
            above |= get_held(bytes, PIECES + HELD, other(party, 1), &mut share);
            if ct::open(above >> 31) != 0 {
                return None;
            }
            Some(Loaded(share))
        })
    }

    /// The party's number.
    pub fn party(&self) -> usize {
        self.party
    }

    /// The pair keys.
    pub fn keys(&self) -> &[[u8; 32]; 3] {
        &self.keys
    }

    /// The pieces of s1.
    pub fn s1(&self) -> &[Vec<u32>; 3] {
        &self.s1
    }

    /// The pieces of s2.
    pub fn s2(&self) -> &[Vec<u32>; 3] {
        &self.s2
    }

    /// The public key, in the encoding of FIPS 204.
    pub fn pk(&self) -> &[u8] {
        &self.pk
    }

    /// t0, as values mod q.
    pub fn t0(&self) -> &[u32] {
        &self.t0
    }

    /// The salts of the seals of the two pieces that the party holds.
    pub fn salts(&self) -> &[[u8; 32]; 3] {
        &self.salts
    }

    /// The seal of the piece that the party lacks.
    pub fn seal(&self) -> &[u8; SEAL] {
        &self.seal
    }
}

/// Code outside the crate reaches no field of a share (s1 is tested at [Share]), and the hook of the tests only under
/// the feature cheat.
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.party;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.keys;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.s2;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.pk;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.t0;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.salts;
/// }
/// ```
///
/// ```compile_fail,E0616
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = &mut share.seal;
/// }
/// ```
///
#[cfg_attr(not(feature = "cheat"), doc = "```compile_fail,E0599")]
#[cfg_attr(feature = "cheat", doc = "```")]
/// fn reach(share: &mut nunatak::keygen::Share) {
///     let _ = share.fields();
/// }
/// ```
#[cfg(doctest)]
struct Private;

#[cfg(test)]
mod tests {
    use super::*;

    /// A share of this number with all three pieces whole.
    fn whole(party: usize) -> Share {
        Share {
            party,
            keys: Box::new([[1; 32]; 3]),
            s1: [vec![2; S1_LEN], vec![3; S1_LEN], vec![4; S1_LEN]],
            s2: [vec![5; S2_LEN], vec![6; S2_LEN], vec![7; S2_LEN]],
            pk: vec![8; PK_LEN],
            t0: vec![9; S2_LEN],
            salts: Box::new([[10; 32]; 3]),
            seal: Box::new([11; SEAL]),
        }
    }

    #[test]
    fn encode_refuses_a_share_of_another_shape_beside_a_twin() {
        let changes: [fn(&mut Share); 15] = [
            |s| s.pk.push(0),
            |s| s.t0.push(0),
            |s| s.s1[1].push(0),
            |s| s.s1[2].push(0),
            |s| s.s2[1].push(0),
            |s| s.s2[2].push(0),
            |s| s.pk.truncate(PK_LEN - 1),
            |s| s.t0.truncate(S2_LEN - 1),
            |s| s.s1[1].truncate(S1_LEN - 1),
            |s| s.s1[2].truncate(S1_LEN - 1),
            |s| s.s2[1].truncate(S2_LEN - 1),
            |s| s.s2[2].truncate(S2_LEN - 1),
            |s| s.t0[0] = Q,
            |s| s.s1[2][7] = 1 << 24,
            |s| s.s2[1][S2_LEN - 1] = u32::MAX,
        ];
        for (k, change) in changes.iter().enumerate() {
            let mut s = whole(0);
            assert!(s.encode().is_some());
            change(&mut s);
            assert!(s.encode().is_none(), "case {k}");
        }
        // A share of party 0 lacks piece 0, which the number 1 reads.
        for number in [0, 1] {
            let mut s = whole(number);
            (s.s1[0], s.s2[0]) = (Vec::new(), Vec::new());
            assert_eq!(s.encode().is_some(), number == 0, "number {number}");
        }
        // A number above 2 reads the pieces 0 and 1, which are whole, so only the test of the number refuses it.
        for number in [2, 3, 256] {
            assert_eq!(whole(number).encode().is_some(), number == 2, "number {number}");
        }
    }

    #[test]
    fn each_call_that_reads_a_share_gives_its_own_field() {
        let s = whole(1);
        assert!(s.party() == 1 && *s.keys() == *s.keys && *s.salts() == *s.salts && *s.seal() == *s.seal);
        assert!(*s.s1() == s.s1 && *s.s2() == s.s2 && s.pk() == s.pk && s.t0() == s.t0);
    }

    #[test]
    fn two_values_of_q_are_out_of_range_beside_a_twin() {
        for (value, above) in [(Q - 1, 0), (Q, 1)] {
            let mut bytes = Vec::new();
            assert_eq!(put_values(&[value, value], &mut bytes) >> 31, above);
            assert_eq!(get_values(&bytes, 0, 2, &mut Vec::new()) >> 31, above);
        }
    }
}
