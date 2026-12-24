//! Loading: the systems of the two-layer forms, decoded from their pins and tested once.

pub(crate) mod key;
pub(crate) mod others;
pub(crate) mod pinned;
pub(crate) mod system;
use crate::forms::level3 as high;
use crate::forms::two_layer;
use crate::header::Header;
use crate::header::Version;
use crate::pins::RING;
use crate::pins::SystemPin;
use crate::pins::TWO_LAYER;
use crate::pins::pin::Pin;
use crate::systems::key::kind_words;
use crate::systems::pinned::Decoded;
use crate::systems::pinned::label_of;
use crate::systems::pinned::list_test;
use crate::systems::pinned::listed;
use crate::systems::system::System;
use crate::table::accumulator;
use crate::table::terms::Terms;
use alloc::vec::Vec;

/// The words of an element of the tables' field.
pub(crate) const ED: usize = 4;

/// The systems that a check can use.
pub(crate) trait Source {
    fn pins(&self) -> &[SystemPin];
    /// System i of the pins, if it was loaded and passed its tests.
    fn ready(&self, i: usize) -> Option<&Decoded<ED>>;
    /// The pins of the tree's middle systems.
    fn pins_below(&self) -> &[Pin];
}

/// The label that the key of a pinned system must hold.
pub(crate) fn label_with_class(p: &SystemPin) -> u64 {
    label_of(&p.pin) | u64::from(p.class) << 48
}
/// The term list of a decoded system, for a system that shares it.
pub(crate) fn list_of(with: Option<&System<ED>>) -> Option<Terms<ED>> {
    match with {
        Some(s) => Some(s.terms.clone()),
        None => None,
    }
}
pub(crate) fn decode(p: &SystemPin) -> Option<Decoded<ED>> {
    decoded(p, None)
}
/// Decodes a system with the tables of one that holds the same files. Each test still runs at its own key.
pub(crate) fn decode_sharing(p: &SystemPin, with: &System<ED>) -> Option<Decoded<ED>> {
    decoded(p, Some(with))
}
/// Tests the files against the pin, builds the evaluators and tests them.
fn decoded(p: &SystemPin, with: Option<&System<ED>>) -> Option<Decoded<ED>> {
    let pre = crate::words(p.pin.prefix()).ok()?;
    let (kp, kinds, terms) = listed(&p.pin, &pre, label_with_class(p), list_of(with))?;
    let sys = System::with_accumulator(&kind_words(&pre, &kp.kinds), terms, with, p.pin.ln()).ok()?;
    list_test(&sys.terms, &p.pin)?;
    two_layer::test(p, &sys)?;
    Some((sys, kinds))
}

/// Whether the pin belongs to the header's form and class.
pub(crate) fn serves(c: &Header, p: &Pin) -> bool {
    p.version() == c.version().byte() && p.lc() == c.lc() && p.ln() == c.ln()
}

/// The longest aggregate under the header, or 0 if no system serves it.
pub(crate) fn max_len_in(s: &impl Source, c: &Header) -> usize {
    let bitmap = (c.n() as usize).div_ceil(8);
    let (head, carried) = match c.version() {
        Version::Tree => (2 + bitmap, carried_below(s.pins_below(), c)),
        Version::Ring | Version::Module => (0, Some(accumulator::words(accumulator::columns(c.ln())))),
        _ => (1 + bitmap, Some(high::CARRIED_WORDS)),
    };
    longest(s.pins(), c, head, carried)
}
/// The words of the accumulator in an aggregate of the tree.
fn carried_below(pins: &[Pin], c: &Header) -> Option<usize> {
    for i in 0..pins.len() {
        if serves(c, &pins[i]) {
            return (pins[i].nv() as usize).checked_add(1)?.checked_mul(ED);
        }
    }
    None
}
/// The longest aggregate under one pin.
fn bytes_under(p: &SystemPin, c: &Header, head: usize, carried: Option<usize>) -> Option<usize> {
    (p.pin.max_words() as usize).checked_add(carried?)?.checked_mul(8)?.checked_add(if c.version().wide() {
        two_layer::head(c, p.class)
    } else {
        head
    })
}
/// The largest such length over the pins that serve the header.
fn longest(pins: &[SystemPin], c: &Header, head: usize, carried: Option<usize>) -> usize {
    let mut most = 0;
    for i in 0..pins.len() {
        if serves(c, &pins[i].pin) {
            match bytes_under(&pins[i], c, head, carried) {
                Some(b) => most = b.max(most),
                None => return 0,
            }
        }
    }
    most
}

fn pins_of(version: Version) -> Vec<SystemPin> {
    match version {
        Version::Ring => RING.to_vec(),
        Version::Module => TWO_LAYER.to_vec(),
        _ => Vec::new(),
    }
}
/// The decoded systems of a two-layer form. A caller loads them once and passes them to each check.
pub struct Systems {
    version: Version,
    pins: Vec<SystemPin>,
    below: Vec<Pin>,
    there: Vec<Option<Decoded<ED>>>,
}
/// Decodes the systems with these system bytes.
pub(crate) fn load(version: Version, wanted: &[u8]) -> Systems {
    let pins = pins_of(version);
    let mut there = Vec::with_capacity(pins.len());
    for i in 0..pins.len() {
        let t = decode_wanted(&pins, &there, i, wanted);
        there.push(t)
    }
    Systems { version, pins, below: Vec::new(), there }
}
/// The first earlier pin that is decoded and has the same tables, or i.
pub(crate) fn sibling(pins: &[SystemPin], there: &[Option<Decoded<ED>>], i: usize) -> usize {
    let mut j = 0;
    while j < i
        && !(there[j].is_some()
            && pins[j].pin.ln() == pins[i].pin.ln()
            && pins[j].pin.terms() == pins[i].pin.terms())
    {
        j += 1
    }
    j
}
fn decode_beside(pins: &[SystemPin], there: &[Option<Decoded<ED>>], i: usize) -> Option<Decoded<ED>> {
    let j = sibling(pins, there, i);
    if j == i {
        return decode(&pins[i]);
    }
    match &there[j] {
        Some(s) => decode_sharing(&pins[i], &s.0),
        None => None,
    }
}
fn decode_wanted(
    pins: &[SystemPin],
    there: &[Option<Decoded<ED>>],
    i: usize,
    wanted: &[u8],
) -> Option<Decoded<ED>> {
    if wanted.contains(&pins[i].class) { decode_beside(pins, there, i) } else { None }
}
impl Source for Systems {
    fn pins(&self) -> &[SystemPin] {
        &self.pins
    }
    fn ready(&self, i: usize) -> Option<&Decoded<ED>> {
        if i >= self.there.len() {
            return None;
        }
        match &self.there[i] {
            Some(t) => Some(t),
            None => None,
        }
    }
    fn pins_below(&self) -> &[Pin] {
        &self.below
    }
}

/// The system bytes of the pins that serve the header.
pub(crate) fn classes_of(pins: &[SystemPin], c: &Header) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..pins.len() {
        if serves(c, &pins[i].pin) {
            out.push(pins[i].class)
        }
    }
    out
}
/// Decodes the systems that serve the header.
pub(crate) fn load_for(version: Version, c: &Header) -> Systems {
    load(version, &classes_of(&pins_of(version), c))
}
/// Whether each system that serves the header is loaded.
pub(crate) fn all_ready(s: &impl Source, c: &Header) -> bool {
    let pins = s.pins();
    for i in 0..pins.len() {
        if serves(c, &pins[i].pin) && s.ready(i).is_none() {
            return false;
        }
    }
    true
}
impl Systems {
    /// Whether these systems can check each aggregate under the header.
    pub fn serves(&self, c: &Header) -> bool {
        self.version == c.version() && all_ready(self, c)
    }
}
pub(crate) fn max_len(c: &Header) -> usize {
    if c.version().wide() { max_len_in(&load(c.version(), &[]), c) } else { max_len_other(c) }
}
fn max_len_other(c: &Header) -> usize {
    max_len_in(&crate::systems::others::load(crate::systems::others::Form::Listed(c.version()), &[]), c)
}

#[cfg(test)]
mod tests;
