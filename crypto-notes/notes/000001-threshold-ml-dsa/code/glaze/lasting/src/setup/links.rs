//! The private and authentic link of a pair in a set-up.
use crate::pairs::{Digest, Pairs, TAG};
use glaze::draw::Draw;
use zeroize::Zeroizing;

/// The name of a pair's link and transfers, from sid and the two numbers.
pub fn pair_name(sid: &Digest, a: usize, b: usize) -> Digest {
    let (numbers, mut out) = (if a < b { [a as u8, b as u8] } else { [b as u8, a as u8] }, [0u8; 64]);
    Draw::new("glaze-lasting/pair-sid", &[sid, &numbers]).fill(&mut out);
    out
}

/// Adds the pad of a message from the first party of way to the second.
fn pad(pairs: &Pairs, name: &Digest, other: usize, way: [usize; 2], number: u8, bytes: &mut [u8]) {
    let mut pad = Zeroizing::new(vec![0u8; bytes.len()]);
    pairs.stream(other, "glaze-lasting/link-pad", way, &[name, &[number]]).squeeze(&mut pad);
    for i in 0..bytes.len() {
        bytes[i] ^= pad[i];
    }
}

/// The tag on padded bytes. The names are those of the pair and the digest.
fn tag(
    pairs: &Pairs,
    names: [&Digest; 2],
    other: usize,
    way: [usize; 2],
    number: u8,
    bytes: &[u8],
) -> [u8; TAG] {
    let mut out = [0u8; TAG];
    let parts: [&[u8]; 4] = [names[0], &[number], names[1], bytes];
    pairs.stream(other, "glaze-lasting/link-tag", way, &parts).squeeze(&mut out);
    out
}

/// Pads and tags a message to the member at place other. The number is the round, and serves once in each direction.
pub fn seal(
    pairs: &Pairs,
    sid: &Digest,
    digest: &Digest,
    other: usize,
    number: u8,
    message: &[u8],
) -> Vec<u8> {
    ct::wiped!(1 << 12, {
        let way = [pairs.party(), pairs.set[other]];
        let (name, mut out) = (pair_name(sid, way[0], way[1]), Vec::with_capacity(message.len() + TAG));
        out.extend_from_slice(message);
        pad(pairs, &name, other, way, number, &mut out);
        let made = tag(pairs, [&name, digest], other, way, number, &out);
        out.extend_from_slice(&made);
        ct::open_slice(&out);
        out
    })
}

/// The message from that member, if its tag holds on this number and digest.
pub fn open(
    pairs: &Pairs,
    sid: &Digest,
    digest: &Digest,
    other: usize,
    number: u8,
    bytes: &[u8],
) -> Option<Zeroizing<Vec<u8>>> {
    ct::wiped!(1 << 12, {
        let (way, cut) = ([pairs.set[other], pairs.party()], bytes.len().checked_sub(TAG)?);
        let name = pair_name(sid, way[0], way[1]);
        let due = tag(pairs, [&name, digest], other, way, number, &bytes[..cut]);
        if !moulin_mpc::channel::same(&due, &bytes[cut..]) {
            return None;
        }
        let mut out = Zeroizing::new(bytes[..cut].to_vec());
        pad(pairs, &name, other, way, number, &mut out);
        Some(out)
    })
}
