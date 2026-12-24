//! The gates of the bound option. A party's seed leaves under pads that the other parties send only on the same view
//! or the same session, so that a copy of the party on a side branch opens nothing while one of them is sound.
use crate::Digest;
use crate::Party;
use crate::frame::hk;
use crate::params::Row;
use crate::wipe::Wiped;
use crate::wipe::xor;

/// Bytes of a gate, which pads a seed of 48 bytes.
pub(crate) const GATE: usize = 48;
/// Bytes that a signer gives each co-signer at Reveal: a tag of 32 bytes, then a gate.
pub(crate) const PASS: usize = 80;

/// The dealers below j, for each of which j lists a gate in round 4 of key generation. The dealers are the parties 1
/// to T.
pub(crate) fn dealers_below(row: &Row, j: Party) -> usize {
    if row.bound { usize::from((j - 1).min(row.t)) } else { 0 }
}
/// The gate of pair number m on view 3, from a list of the pairs' secrets of 64 bytes each.
fn pair_gate(links: &[u8], m: usize, view: &Digest) -> Wiped<[u8; GATE]> {
    hk(b"open").part(&links[64 * m..64 * m + 64]).part(view).secret()
}
/// Adds the gates of all pairs in the list to an opening, which may be empty.
pub(crate) fn add_gates(links: &[u8], view: &Digest, opening: &mut [u8]) {
    for m in 0..links.len() / 64 {
        xor(opening, &pair_gate(links, m, view).0[..]);
    }
}
/// The gates of the first count pairs in the list.
pub(crate) fn list_gates(links: &[u8], count: usize, view: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    for m in 0..count {
        out.extend_from_slice(&pair_gate(links, m, view).0[..]);
    }
    out
}

/// Bytes of a Reveal value in a bound session of t signers: the gated seed, then a tag and a gate for each co-signer.
pub(crate) fn gated_len(t: usize) -> usize {
    GATE + PASS * (t - 1)
}
/// The first member whose Reveal value has another length, or 0.
pub(crate) fn misfit(members: &[Party], values: &[Vec<u8>]) -> Party {
    let mut bad = 0;
    for m in 0..values.len() {
        if (bad == 0) & (values[m].len() != gated_len(values.len())) {
            bad = members[m];
        }
    }
    bad
}
/// Removes from the seed of member m the gate of member l, which lists m at place m among its co-signers, or at m - 1
/// past l.
fn remove_gate(value: &[u8], l: usize, m: usize, sd: &mut [u8]) {
    if l != m {
        let end = GATE + PASS * (m + usize::from(m < l));
        xor(sd, &value[end - GATE..end]);
    }
}
/// The seed of member m, in the clear.
fn clear_seed(values: &[Vec<u8>], m: usize) -> Vec<u8> {
    let mut sd = values[m][..GATE].to_vec();
    for l in 0..values.len() {
        remove_gate(&values[l], l, m, &mut sd);
    }
    sd
}
/// Appends the first count tags of a Reveal value.
fn put_tags(value: &[u8], count: usize, out: &mut Vec<u8>) {
    for a in 0..count {
        out.extend_from_slice(&value[GATE + PASS * a..GATE + PASS * a + 32]);
    }
}
fn clear_value(values: &[Vec<u8>], m: usize) -> Vec<u8> {
    let mut out = clear_seed(values, m);
    put_tags(&values[m], values.len() - 1, &mut out);
    out
}
/// The Reveal values of all members less their gates: each seed in the clear, then its tags. All values have their
/// length.
pub(crate) fn clear_values(values: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for m in 0..values.len() {
        out.push(clear_value(values, m));
    }
    out
}
/// The same for one of two signers, whose seed lies under the gate that ends the value of the second.
pub(crate) fn clear_other(other: &[u8], mine: &[u8]) -> Vec<u8> {
    let mut out = other[..PASS].to_vec();
    xor(&mut out[..GATE], &mine[mine.len() - GATE..]);
    out
}
