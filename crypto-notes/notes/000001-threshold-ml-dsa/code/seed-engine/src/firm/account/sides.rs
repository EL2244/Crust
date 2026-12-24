//! The linear sides of rows: words at a holder, messages in a shadow, and terms in both.
use super::*;

/// The round, the label and the marks of what was asked.
pub(super) fn title(r: usize, label: &Digest, ask: &[bool]) -> Vec<u8> {
    let mut out = Vec::with_capacity(68 + ask.len());
    out.extend_from_slice(&(r as u32).to_le_bytes());
    out.extend_from_slice(label);
    for i in 0..ask.len() {
        out.push(ask[i] as u8);
    }
    out
}

/// Words that wait, under a title and for a prover.
pub(super) type Waiting = (Vec<u8>, usize, Vec<Data>);

pub(super) fn waits(entry: &Waiting, name: &[u8], j: usize) -> bool {
    entry.0[..] == *name && entry.1 == j && !entry.2.is_empty()
}

/// The first entry with words for j under this title.
pub(super) fn waiting(all: &[Waiting], name: &[u8], j: usize) -> Option<usize> {
    for i in 0..all.len() {
        if waits(&all[i], name, j) {
            return Some(i);
        }
    }
    None
}

pub(super) fn seen(all: &[Waiting], name: &[u8]) -> bool {
    let mut out = false;
    for i in 0..all.len() {
        out |= all[i].0[..] == *name;
    }
    out
}

/// Takes the words of prover of, if it is j.
pub(super) fn own(all: &mut Vec<Data>, of: usize, j: usize, out: Vec<Data>) -> Vec<Data> {
    if of == j { core::mem::take(all) } else { out }
}

/// Leaves the words of all provers under this title, and gives those of j.
pub(super) fn leave(
    into: &mut Vec<Waiting>,
    name: &[u8],
    list: &[usize],
    all: &mut [Vec<Data>],
    j: usize,
) -> Vec<Data> {
    let mut out = Vec::new();
    for i in 0..list.len() {
        out = own(&mut all[i], list[i], j, out);
        into.push((name.to_vec(), list[i], core::mem::take(&mut all[i])));
    }
    out
}

/// The words of j. Those of the other provers that the mirror serves wait there, under the round, the label and
/// what was asked.
pub(super) fn drawn(
    mirror: &mut Mirror,
    keys: &Keys,
    (r, label): (usize, &Digest),
    (asks, ask): (&[Ask], &[bool]),
    j: usize,
) -> Vec<Data> {
    let (online, name) = (mirror.plan.parties.preparers, title(r, label, ask));
    if let Some(i) = waiting(&mirror.words, &name, j) {
        return core::mem::take(&mut mirror.words[i].2);
    }
    if seen(&mirror.words, &name) || (mirror.provers >> j) & 1 == 0 {
        return words::words(keys, label, online, asks, ask, j);
    }
    let mut all = words::of_all(keys, label, online, asks, ask, mirror.provers);
    leave(&mut mirror.words, &name, &members(mirror.provers), &mut all, j)
}

/// The words of j in round r that a holder is asked for.
pub(super) fn asked(
    keys: Option<&Keys>,
    mirror: &mut Mirror,
    views: &[Digest],
    (r, j): (usize, usize),
    (asks, ask): (&[Ask], &[bool]),
) -> Vec<Data> {
    if let (Some(keys), true) = (keys, ask.contains(&true)) {
        return drawn(mirror, keys, (r, &words::label(&views[0], r, &views[r - 1])), (asks, ask), j);
    }
    Vec::new()
}

/// Zeros in the form of the points of a vector.
pub(super) fn nought(terms: &Terms, load: &Load) -> Data {
    let small = if load.ask.class == Class::Bits { Ring::Bit } else { load.ring };
    zeros(small, load.ask.count, terms.small().m)
}

/// Minus the bytes of a vector.
pub(super) fn less(terms: &Terms, load: &Load, lanes: usize, b: &[u8]) -> Result<Data, Abort> {
    if load.ring.whole() {
        return Ok(minus(load.ring, &zeros(load.ring, lanes, 1), &Data::decode(load.ring, lanes, b)?));
    }
    let mut sum = nought(terms, load);
    if let Ring::Z(_) = load.ring {
        return Ok(minus(load.ring, &sum, &loads::take(terms, load, b)?));
    }
    let less = [1, mldsa::Q - 1, fp::MOD - 1][load.ask.class as usize];
    loads::add_scaled(terms, load.ask.class, &mut sum, &loads::take(terms, load, b)?, less);
    Ok(sum)
}

/// The weight of the word of j in a vector.
pub(super) fn word_weight(terms: &Terms, load: &Load, j: usize) -> u32 {
    if let Carry::Plain(_) = load.carry {
        loads::weight(terms, load.ask.class, load.senders, j, 0)
    } else {
        1
    }
}

/// The weighted word of j in a vector, or zeros if it has none.
pub(super) fn worded(terms: &Terms, load: &Load, lanes: usize, j: usize, words: &mut [Data]) -> Data {
    let Some(w) = load.word else { return nought(terms, load) };
    let word = core::mem::replace(&mut words[w], Data::None);
    if load.ring.whole() {
        return weighed(terms, load.ring, &tally::whole(terms, load.ring, lanes, word), load.senders, j);
    }
    if let Ring::Z(_) = load.ring {
        return word;
    }
    let mut sum = nought(terms, load);
    loads::add_scaled(terms, load.ask.class, &mut sum, &word, word_weight(terms, load, j));
    sum
}

/// Minus each element.
pub(super) fn negate(rings: &[Ring], ends: &mut [Data]) {
    for i in 0..rings.len() {
        ends[i] = minus(rings[i], &zeros(rings[i], 1, 1), &ends[i]);
    }
}

/// Appends the weighted words of j for a tally, which stand from first on.
pub(super) fn end_words(
    terms: &Terms,
    rings: &[Ring],
    (online, j): (Set, usize),
    words: &mut [Data],
    first: usize,
    ends: &mut Vec<Data>,
) {
    for i in 0..rings.len() {
        let word = core::mem::replace(&mut words[first + i], Data::None);
        ends.push(weighed(terms, rings[i], &tally::whole(terms, rings[i], 1, word), online, j));
    }
}

/// Adds the further linear parts of a place.
pub(super) fn linear_parts(flat: &Plan, store: &Store, step: &Step, class: Class, j: usize, sum: &mut Data) {
    for k in 0..step.parts.len() {
        let part = step.parts[k];
        let factor = loads::weight(&flat.terms, class, step.senders, j, flat.nodes[part.0].slot);
        loads::add_scaled(&flat.terms, class, sum, store.point(part), factor);
    }
}

pub(super) fn linear_plain(flat: &Plan, store: &Store, step: &Step, class: Class, j: usize, sum: &mut Data) {
    let factor = loads::weight(&flat.terms, class, step.senders, j, step.slot);
    loads::add_scaled(&flat.terms, class, sum, &loads::part(flat, store, step), factor);
    linear_parts(flat, store, step, class, j, sum);
}

/// Adds the linear part of the term of j in a vector, on a plan with no dots.
pub(super) fn linear(flat: &Plan, store: &Store, load: &Load, j: usize, sum: &mut Data) {
    let (terms, class) = (&flat.terms, load.ask.class);
    match load.carry {
        Carry::Bare(at) => {
            loads::add_scaled(terms, class, sum, &loads::part(flat, store, &flat.steps[at]), 1)
        }
        Carry::Plain(at) if class != Class::Bits => linear_plain(flat, store, &flat.steps[at], class, j, sum),
        _ => loads::add_scaled(terms, class, sum, &loads::term(flat, store, load, j), 1),
    }
}
