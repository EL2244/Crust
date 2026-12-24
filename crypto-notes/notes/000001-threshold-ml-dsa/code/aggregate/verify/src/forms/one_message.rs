//! The first steps of Verify in the tree and in the form near category 3.

use crate::api::Message;
use crate::api::Need;
use crate::api::Refusal;
use crate::bytes;
use crate::forms::level3 as high;
use crate::forms::tree;
use crate::header::Header;
use crate::header::Version;
use crate::pins::SystemPin;
use crate::signers::Signers;
use crate::systems;
use crate::systems::ED;
use crate::systems::Source;
use crate::systems::pinned::Decoded;

/// The largest cap on the depth of a tree.
pub const MAX_DEPTH: u8 = 32;

/// What the first steps hand to a form's own steps.
pub(crate) struct Read<'a> {
    pub(crate) header: &'a Header,
    pub(crate) message: &'a Message,
    pub(crate) class: u8,
    /// The depth byte of the tree, else 0.
    pub(crate) depth: u8,
    /// The bitmap, filled with zeros to the words of the class.
    pub(crate) bits: &'a [u64],
    /// The bytes after the bitmap.
    pub(crate) words: &'a [u8],
}

/// Steps 1 to 5, then the form's own steps.
pub(crate) fn verify_in(
    entry: Version,
    s: &crate::systems::others::Systems,
    c: &Header,
    m: &Message,
    b: &[u8],
    need: Need,
    max_depth: u8,
) -> Result<Signers, Refusal> {
    crate::demand(entry.serves(c.version()), Refusal::Unsupported)?;
    let (n, is_tree) = (c.n() as usize, c.version() == Version::Tree);
    let max_len = systems::max_len_in(s, c);
    if max_len == 0 || !need.valid() || !(1..=MAX_DEPTH).contains(&max_depth) {
        return Err(Refusal::Unsupported);
    }
    let (&class, rest) = b.split_first().ok_or(Refusal::Length)?;
    let parts = bytes::split(rest, is_tree, n, max_len - 1)?;
    let (bits, _) = bytes::bits(parts.bitmap, n, (1 << c.lc()) / 64)?;
    crate::demand(parts.depth <= max_depth, Refusal::TooDeep)?;
    let weight = weight_met(c, &bits, need)?;
    let (p, chosen) = named(s, c, class)?;
    let read = Read { header: c, message: m, class, depth: parts.depth, bits: &bits, words: parts.words };
    match c.version() {
        Version::Tree => tree::check(s, p, chosen, &read)?,
        _ => high::check(p, chosen, &read)?,
    }
    Ok(Signers::new(c.id(), m, bits, weight, c.total()))
}

/// The weight of the set indices, if it meets the need.
pub(crate) fn weight_met(c: &Header, bits: &[u64], need: Need) -> Result<u64, Refusal> {
    let mut weight = 0;
    for i in 0..c.n() as usize {
        if bits[i / 64] >> (i % 64) & 1 == 1 {
            weight += c.weight(i)
        }
    }
    if need.met(weight, c.total()) { Ok(weight) } else { Err(Refusal::BelowNeed) }
}

/// The loaded system with this system byte.
pub(crate) fn named<'a>(
    s: &'a impl Source,
    c: &Header,
    class: u8,
) -> Result<(&'a SystemPin, &'a Decoded<ED>), Refusal> {
    let pins = s.pins();
    let first =
        first_named(pins, c, class).ok_or(Refusal::Proof(crate::Error::Check(crate::Check::SystemByte)))?;
    let got = s.ready(first).ok_or(Refusal::Unsupported)?;
    Ok((&pins[first], got))
}
fn names(p: &SystemPin, c: &Header, class: u8) -> bool {
    systems::serves(c, &p.pin) && p.class == class
}
fn first_named(pins: &[SystemPin], c: &Header, class: u8) -> Option<usize> {
    for i in 0..pins.len() {
        if names(&pins[i], c, class) {
            return Some(i);
        }
    }
    None
}
