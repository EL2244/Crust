//! The tests of a pin's files at loading. The key hashes the prefix and the pieces. The file of a term list
//! must have the digest that the source pins (Pin::terms), and the test each_list_gives_its_pieces ties the
//! files with these digests to their pieces (scheme, section 11). The list also meets one pinned value at a
//! point that the key fixes, which tests the decoder and the evaluators.

use crate::Error;
use crate::pins::pin::Pin;
use crate::systems::system::System;
use crate::table::terms::PlacedPrefix;
use crate::table::terms::Terms;
use alloc::vec::Vec;

/// A system, and for each table the parameter set that proves it, if it is a circuit.
pub(crate) type Decoded<const D: usize> = (System<D>, Vec<Option<usize>>);

/// Decodes and tests a system, with its term list if the caller has it.
pub(crate) fn decode_with_list<const D: usize>(
    p: &Pin,
    label: u64,
    list: Option<Terms<D>>,
    build: impl FnOnce(&[&[u64]], Terms<D>) -> Result<System<D>, Error>,
) -> Option<Decoded<D>> {
    let pre = crate::words(p.prefix()).ok()?;
    let (kp, kinds, terms) = listed(p, &pre, label, list)?;
    let words: Vec<&[u64]> = kp.kinds.iter().map(|&(from, to)| &pre[from..to]).collect();
    let sys = build(&words, terms).ok()?;
    point_test(&sys, p)?;
    Some((sys, kinds))
}

/// The prefix, the parameter set of each table, and the term list.
pub(crate) type Listed<const D: usize> = (PlacedPrefix, Vec<Option<usize>>, Terms<D>);
/// All that comes before the system is built.
pub(crate) fn listed<const D: usize>(
    p: &Pin,
    pre: &[u64],
    label: u64,
    list: Option<Terms<D>>,
) -> Option<Listed<D>> {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    crate::oracle::forms_agree().then_some(())?;
    if !key_holds::<D>(p, pre) {
        return None;
    }
    let kp = crate::systems::key::place_prefix(pre, p.label()).ok()?;
    if kp.ed != D as u64 {
        return None;
    }
    let kinds = kinds_named(&kp.codes);
    let terms = list_or_decoded(p, list)?;
    if !agrees(p, label, &kp, &terms) {
        return None;
    }
    Some((kp, kinds, terms))
}
/// Whether the pin, its prefix and the term list agree on their numbers.
fn agrees<const D: usize>(p: &Pin, label: u64, kp: &PlacedPrefix, terms: &Terms<D>) -> bool {
    p.label() == label
        && kp.hw == crate::inner_hash::hw::<D>() as u64
        && kp.mu_max == u64::from(terms.mu_max)
        && kp.m_max == u64::from(terms.m_max)
        && kp.lty == u64::from(terms.lty)
        && u64::from(p.nv()) == u64::from(terms.mu_max) + u64::from(terms.m_max) + 2 + u64::from(terms.lty)
        && !class_from(&kp.codes, 2 + kp.kinds.len() as u64)
}
fn list_or_decoded<const D: usize>(p: &Pin, list: Option<Terms<D>>) -> Option<Terms<D>> {
    match list {
        Some(t) => Some(t),
        None => crate::table::decode::decode::<D>(p.terms()).ok(),
    }
}
/// Whether the prefix and the pieces hash to the key.
fn key_holds<const D: usize>(p: &Pin, pre: &[u64]) -> bool {
    let Ok(pieces) = crate::words(p.pieces()) else {
        return false;
    };
    let mut w = pre.to_vec();
    w.extend_from_slice(&pieces);
    match crate::inner_hash::hash::<D>(&w, crate::domains::KEY, 0) {
        Ok(key) => key.words() == p.key(),
        Err(_) => false,
    }
}
/// The parameter set that the kind of each table names.
fn kinds_named(codes: &[(u64, [u64; 8])]) -> Vec<Option<usize>> {
    let mut kinds = Vec::with_capacity(codes.len());
    for i in 0..codes.len() {
        let class = codes[i].0;
        kinds.push(if class >= 2 { Some((class - 2) as usize) } else { None })
    }
    kinds
}
/// Whether a table has a kind from "bound" on.
fn class_from(codes: &[(u64, [u64; 8])], bound: u64) -> bool {
    for i in 0..codes.len() {
        if codes[i].0 >= bound {
            return true;
        }
    }
    false
}

/// The label without the system byte.
pub(crate) fn label_of(p: &Pin) -> u64 {
    let y = match p.system() {
        crate::pins::pin::Which::Middle => 0,
        crate::pins::pin::Which::Outer => 1,
    };
    u64::from(p.version()) | u64::from(p.lc()) << 8 | u64::from(p.ln()) << 16 | y << 24
}

/// The label of the point at which a term list is tested.
pub(crate) const POINT_TAG: &[u8] = b"aggregate/table-point";

/// A point of nv elements, drawn from the key.
pub(crate) fn table_point<const D: usize>(key: &[u64], nv: usize, tag: &[u8]) -> Vec<crate::field::E<D>> {
    let out = drawn_words(key, tag, D * nv);
    let mut point = Vec::with_capacity(nv);
    for i in 0..nv {
        point.push(element(&out[D * i..D * i + D]))
    }
    point
}
/// The first n words of SHAKE256 of the tag and the key.
pub(crate) fn drawn_words(key: &[u64], tag: &[u8], n: usize) -> Vec<u64> {
    let mut input = tag.to_vec();
    for i in 0..key.len() {
        input.extend_from_slice(&key[i].to_le_bytes())
    }
    let mut out = alloc::vec![0u64; n];
    crate::shake::shake256_of(&input, &mut out);
    out
}
fn element<const D: usize>(w: &[u64]) -> crate::field::E<D> {
    let mut e = [0; D];
    e.copy_from_slice(w);
    crate::field::E(e)
}

/// Tests the term list, and each evaluator of the whole table that a check takes.
pub(crate) fn point_test<const D: usize>(sys: &System<D>, p: &Pin) -> Option<()> {
    let (point, value) = list_test(&sys.terms, p)?;
    if sys.read_by_parts() {
        return Some(());
    }
    if sys.table_value(&point).ok()? != value {
        return None;
    }
    sys.plans_test(&point, value)
}

/// Tests the term list against the pinned value. It gives the point and the value.
pub(crate) fn list_test<const D: usize>(
    terms: &Terms<D>,
    p: &Pin,
) -> Option<(Vec<crate::field::E<D>>, crate::field::E<D>)> {
    if p.value().len() != D {
        return None;
    }
    let value = element(p.value());
    let point = table_point::<D>(p.key(), p.nv() as usize, POINT_TAG);
    let listed = terms.eval(&point).ok()?;
    if listed != value {
        return None;
    }
    Some((point, value))
}
