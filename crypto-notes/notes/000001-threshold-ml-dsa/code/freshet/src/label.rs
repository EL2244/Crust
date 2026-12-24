//! Each use of the hash G in a view, with its label and the form of its input. Parties enter by their numbers.
use crate::setting::{SPICE_LEN, TAG_LEN};
use crate::{Digest, SALT_LEN};
use nilas::commit::digest_from;
use nilas::hash::g;
use quorum_lock::field::{Elem, ZERO, encode};
use range_keys::hash::g_values;
use zeroize::Zeroize;

fn joined(a: &[u8], b: &[u8], c: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len() + c.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(c);
    out
}

/// The digest of a table for n parties.
pub fn table(n: usize, bytes: &[u8]) -> Digest {
    digest_from(&g(b"freshet/table", &joined(&[n as u8], bytes, &[]), 64), 0)
}

/// The digest of the identity keys and their frame.
pub fn members(n: usize, keys: &[u8], frame: &[u8]) -> Digest {
    digest_from(&g(b"freshet/members", &joined(&[n as u8], keys, frame), 64), 0)
}

/// The digest of a proposal under a table. The message begins with its view and the note.
pub fn digest(tab: &Digest, message: &[u8]) -> Digest {
    digest_from(&g(b"freshet/digest", &joined(tab, message, &[]), 64), 0)
}

/// The two multipliers of a proposal.
pub fn multipliers(dig: &Digest) -> [Elem; 2] {
    let values = g_values(b"freshet/multipliers", dig, 0, 18).1;
    let mut out = [ZERO; 2];
    out[0].copy_from_slice(&values[..9]);
    out[1].copy_from_slice(&values[9..]);
    out
}

/// The value under which a voter hashes its tags, from its secret seed.
pub fn spice(seed: &[u8], lock: u8, dig: &Digest) -> [u8; SPICE_LEN] {
    let mut input = joined(seed, &[lock], dig);
    let mut out = [0; SPICE_LEN];
    let mut hash = g(b"freshet/spice", &input, SPICE_LEN);
    out.copy_from_slice(&hash);
    input.zeroize();
    hash.zeroize();
    out
}

/// The digest, the bytes between and the element.
fn on_element(dig: &Digest, between: &[u8], value: &Elem) -> Vec<u8> {
    let mut input = Vec::with_capacity(64 + between.len() + 26);
    input.extend_from_slice(dig);
    input.extend_from_slice(between);
    encode(value, &mut input);
    input
}

/// The tag of voter i on the value that the row of j takes at i.
pub fn tag(dig: &Digest, lock: u8, spice: &[u8], i: u8, j: u8, value: &Elem) -> [u8; TAG_LEN] {
    let mut between = [0; SPICE_LEN + 3];
    between[0] = lock;
    between[1..SPICE_LEN + 1].copy_from_slice(spice);
    between[SPICE_LEN + 1] = i;
    between[SPICE_LEN + 2] = j;
    let mut input = on_element(dig, &between, value);
    let mut out = [0; TAG_LEN];
    let mut hash = g(b"freshet/tag", &input, TAG_LEN);
    out.copy_from_slice(&hash);
    input.zeroize();
    hash.zeroize();
    out
}

/// The check of voter i on its value of the opened polynomial: 32 bytes in the first lock and 24 in the second.
pub fn check(dig: &Digest, lock: u8, i: u8, value: &Elem) -> Vec<u8> {
    let mut input = on_element(dig, &[i], value);
    let out = if lock == 0 { g(b"freshet/check", &input, 32) } else { g(b"freshet/key", &input, 24) };
    input.zeroize();
    out
}

/// The salt, from the encoded polynomial that the first lock opens.
pub fn salt(dig: &Digest, opened: &[u8]) -> [u8; SALT_LEN] {
    let mut out = [0; SALT_LEN];
    out.copy_from_slice(&g(b"freshet/salt", &joined(dig, opened, &[]), SALT_LEN));
    out
}

/// The n values that hide the share of voter i.
pub fn pad(dig: &Digest, i: u8, key: &Elem, n: usize) -> Vec<u32> {
    let mut input = on_element(dig, &[i], key);
    let out = g_values(b"freshet/pad", &input, 0, n).1;
    input.zeroize();
    out
}

/// A receiver's values for mixing shares and for guessing false ones. They are new for each set of shares, and are
/// drawn after these shares are in, so they may show.
pub fn private(coins: &[u8; 32], dig: &Digest, shares: &[u8], n: usize) -> Vec<u32> {
    let mut input = joined(coins, dig, shares);
    let out = g_values(b"freshet/private", &input, 0, n).1;
    input.zeroize();
    ct::open_slice(&out);
    out
}
