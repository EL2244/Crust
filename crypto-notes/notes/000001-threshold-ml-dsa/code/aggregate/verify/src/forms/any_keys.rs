//! VerifyAny (unregistered keys, section 7).

pub(crate) mod records;
use crate::api::Refusal;
use crate::bytes;
use crate::domains::OUTER_LEVEL;
use crate::field::E;
use crate::forms::any_keys::records::Entry;
use crate::forms::any_keys::records::RowOf;
use crate::forms::any_keys::records::Words;
use crate::header::SaltWords;
use crate::header::salt_of;
use crate::inner_hash::Salt;
use crate::outer::steps::Claimed;
use crate::pins::SystemPin;
use crate::systems::ED;
use crate::systems::Source;
use crate::systems::pinned::Decoded;
use crate::systems::system::System;
use crate::table::accumulator;
use alloc::vec;
use alloc::vec::Vec;

/// The version byte.
pub(crate) const VERSION: u8 = 0x79;
/// The most entries of a call.
pub const MOST_ENTRIES: usize = records::LEAVES * records::HELD;
/// The cap on the blocks that the entries of a call take.
pub const MOST_BLOCKS: usize = 1 << 17;
// With the digests of keys and lists, and 2^13 blocks for the outer proof, a check stays within 2^18 blocks.
const _: () = assert!(MOST_BLOCKS + 17 * MOST_ENTRIES + (1 << 13) <= 1 << 18);
/// The size whose free column coordinates serve inner proofs of 2^ln slots.
pub(crate) const fn columns_class(ln: u8) -> u8 {
    if ln > 8 { 12 } else { 11 }
}
const fn columns(ln: u8) -> usize {
    accumulator::columns(columns_class(ln))
}
const _: () = assert!(columns(6) == 20 && columns(8) == 20 && columns(10) == 21);
const HW: usize = crate::inner_hash::hw::<ED>();
/// For each class, ln and the top of its pair table.
pub type TableDigests = [(u8, [u64; HW])];

/// The tests of the evaluators at loading.
pub(crate) fn test(p: &SystemPin, sys: &System<ED>) -> Option<()> {
    sys.own.as_ref()?.test(p.pin.key(), &sys.terms)?;
    sys.accumulator.as_ref()?.test(&sys.terms, p.pin.key())?;
    records::test(p.pin.key(), p.pin.ln().into(), sys.stack)
}
/// The class ln and the count of inner proofs under this system byte.
pub(crate) fn form_of(class: u8) -> Option<(u8, usize)> {
    match class {
        109 | 111 => Some((6, 1)),
        13 | 15 => Some((8, 1)),
        29 | 31 => Some((8, records::LEAVES)),
        141 | 143 => Some((10, 1)),
        169 | 171 => Some((10, records::LEAVES)),
        _ => None,
    }
}
/// The longest aggregate over n entries under one pin.
fn bytes_under(p: &SystemPin, n: usize) -> Option<usize> {
    let k = match form_of(p.class) {
        Some(form) => form.1,
        None => records::LEAVES,
    };
    let words = (p.pin.max_words() as usize).checked_add(ED * k + accumulator::words(columns(p.pin.ln())))?;
    words.checked_mul(8)?.checked_add(1 + k * n.div_ceil(8))
}
/// The longest aggregate over n entries.
pub(crate) fn max_len_in(s: &impl Source, n: usize) -> usize {
    let (pins, mut most) = (s.pins(), 0);
    for i in 0..pins.len() {
        match bytes_under(&pins[i], n) {
            Some(b) => most = b.max(most),
            None => return 0,
        }
    }
    most
}
fn places_of(bits: &[u64], count: usize) -> Vec<u32> {
    let mut places = Vec::with_capacity(count);
    for j in 0..bits.len() {
        crate::forms::two_layer::put_indices(bits[j], 64 * j as u32, &mut places)
    }
    places
}
fn add_to(union: &mut [u64], bits: &[u64]) {
    for j in 0..bits.len() {
        union[j] |= bits[j]
    }
}
/// The places that one bitmap sets, which join the union.
fn read_leaf(map: &[u8], n: usize, ln: u8, union: &mut [u64]) -> Result<Vec<u32>, Refusal> {
    let (bits, count) = bytes::bits(map, n, union.len())?;
    crate::demand(records::SPARE + count <= 1 << ln, Refusal::Bitmap)?;
    add_to(union, &bits);
    Ok(places_of(&bits, count))
}
/// Steps 4 and 5.
fn read_leaves(maps: &[u8], k: usize, n: usize, ln: u8) -> Result<Vec<Vec<u32>>, Refusal> {
    let (width, mut leaves, mut union) = (n.div_ceil(8), Vec::new(), vec![0u64; n.div_ceil(64)]);
    for c in 0..k {
        leaves.push(read_leaf(&maps[c * width..(c + 1) * width], n, ln, &mut union)?)
    }
    crate::demand(bytes::ones(&union) == n, Refusal::Cover)?;
    Ok(leaves)
}
/// Whether messages of these lengths keep the cap on blocks.
fn within_cap(lengths: &[usize]) -> bool {
    let mut sum = 0usize;
    for i in 0..lengths.len() {
        sum = sum.saturating_add(records::blocks(lengths[i]))
    }
    sum <= MOST_BLOCKS
}
fn lengths_of(entries: &[impl Entry]) -> Vec<usize> {
    let mut out = Vec::with_capacity(entries.len());
    for i in 0..entries.len() {
        out.push(entries[i].text().len())
    }
    out
}
fn names(p: &SystemPin, class: u8) -> bool {
    p.class == class
}
fn first_named(pins: &[SystemPin], class: u8) -> Option<usize> {
    for i in 0..pins.len() {
        if names(&pins[i], class) {
            return Some(i);
        }
    }
    None
}
fn root_of(roots: &TableDigests, ln: u8) -> Option<usize> {
    for i in 0..roots.len() {
        if roots[i].0 == ln {
            return Some(i);
        }
    }
    None
}
/// The cap of step 1, then the check.
pub(crate) fn verify_in<T: Entry>(
    s: &impl Source,
    roots: &TableDigests,
    entries: &[T],
    b: &[u8],
) -> Result<(), Refusal> {
    crate::demand(within_cap(&lengths_of(entries)), Refusal::Unsupported)?;
    verify_by(s, roots, entries.len(), move || records::rows(entries), b)
}
/// The check on n records, which are made after steps 1 to 5. Making them refuses nothing.
pub(crate) fn verify_by<K: Words>(
    s: &impl Source,
    roots: &TableDigests,
    n: usize,
    rows: impl FnOnce() -> Vec<RowOf<K>>,
    b: &[u8],
) -> Result<(), Refusal> {
    let max_len = max_len_in(s, n.min(MOST_ENTRIES));
    if n == 0 || n > MOST_ENTRIES || max_len == 0 {
        return Err(Refusal::Unsupported);
    }
    if b.len() > max_len {
        return Err(Refusal::Length);
    }
    let (&class, rest) = b.split_first().ok_or(Refusal::Length)?;
    let (ln, k) = form_of(class).ok_or(Refusal::Proof(crate::Error::Check(crate::Check::SystemByte)))?;
    let len = k * n.div_ceil(8);
    if rest.len() < len || !(rest.len() - len).is_multiple_of(8) {
        return Err(Refusal::Length);
    }
    let (maps, words) = rest.split_at(len);
    let leaves = read_leaves(maps, k, n, ln)?;
    let pins = s.pins();
    let first = first_named(pins, class).ok_or(Refusal::Unsupported)?;
    let p = &pins[first];
    let there = s.ready(first).ok_or(Refusal::Unsupported)?;
    if ln != p.pin.ln() {
        return Err(Refusal::Unsupported);
    }
    let root = &roots[root_of(roots, ln).ok_or(Refusal::Unsupported)?].1;
    let rows = records::sorted(&rows());
    proved(p, there, root, class, &rows, &leaves, words)
}
/// The words that the statement shows of an inner proof.
const SHOWN: usize = 1 + HW + 7 + 2 * ED;
fn value_of<K: Words>(rows: &[RowOf<K>], ln: usize, z: E<ED>) -> Option<E<ED>> {
    records::value_at(rows, ln, z)
}
/// The salt of each list, and its record table at its point.
fn read_lists<K: Words>(
    ln: usize,
    rows: &[RowOf<K>],
    leaves: &[Vec<u32>],
    points: &[u64],
) -> Option<(Vec<SaltWords>, Vec<E<ED>>)> {
    let (mut sigmas, mut values) = (Vec::new(), Vec::new());
    for c in 0..leaves.len() {
        let (own, z) = (records::picked(rows, &leaves[c])?, &points[ED * c..ED * (c + 1)]);
        sigmas.push(records::sigma(&own));
        values.push(value_of(&own, ln, E([z[0], z[1], z[2], z[3]]))?)
    }
    Some((sigmas, values))
}
fn salts_of(sigmas: &[SaltWords]) -> Vec<Salt> {
    let mut salts = Vec::new();
    for c in 0..sigmas.len() {
        salts.push(salt_of(&sigmas[c]))
    }
    salts
}
/// The payload: count of slots in use, digest, salt, point and value of each list.
fn payload_of(
    leaves: &[Vec<u32>],
    digests: &[records::Digest],
    salts: &[Salt],
    points: &[u64],
    values: &[E<ED>],
) -> Vec<u64> {
    let mut payload = Vec::new();
    for c in 0..leaves.len() {
        payload.push((records::SPARE + leaves[c].len()) as u64);
        payload.extend_from_slice(&digests[c]);
        payload.extend_from_slice(&salts[c]);
        payload.extend_from_slice(&points[ED * c..ED * (c + 1)]);
        payload.extend_from_slice(&values[c].0)
    }
    payload
}
/// Steps 6 to 9.
fn proved<K: Words>(
    p: &SystemPin,
    there: &Decoded<ED>,
    root: &[u64; HW],
    class: u8,
    rows: &[RowOf<K>],
    leaves: &[Vec<u32>],
    words: &[u8],
) -> Result<(), Refusal> {
    let (sys, kinds) = there;
    let Some(&Some(kind)) = kinds.first() else {
        return Err(Refusal::Unsupported);
    };
    let fits = kind < sys.params.len() && sys.params[kind].payload == leaves.len() * SHOWN;
    crate::demand(fits, Refusal::Unsupported)?;
    let (cols, sent) = (columns(p.pin.ln()), ED * leaves.len());
    let (carried, proof) = bytes::acc_and_proof(words, 1, sent + accumulator::words(cols) - 1)?;
    let (points, acc) = carried.split_at(sent);
    let (sigmas, values) = read_lists(p.pin.ln().into(), rows, leaves, points).ok_or(Refusal::Unsupported)?;
    let (salts, (id, sigma)) = (salts_of(&sigmas), records::named(&sigmas));
    let digests = records::digests(&salts, rows, leaves).ok_or(Refusal::Unsupported)?;
    let payload = payload_of(leaves, &digests, &salts, points, &values);
    let acc = accumulator::expand_at(sys.stack, cols, acc);
    let stmt = crate::statement::build::statement::<ED>(
        OUTER_LEVEL,
        p.pin.key(),
        root,
        &salt_of(&sigma),
        &acc,
        &payload,
    );
    let claimed = Claimed { class, id: &id, ty: 0, stmt: &stmt };
    sys.check_with_accumulator(kind, &claimed, &proof, |_| Some(E::ZERO)).map_err(|e| Refusal::Proof(e))
}
