//! Commits C2 and samples it, then opens C1 and C2 together, and states the round errors of that opening.
//! It follows moraine-flat-registered.md, section 3, steps 6, 7 and 13, and moraine-flat.md, section 6.
use crate::opening::Committed;
use crate::opening::errors_with;
use crate::opening::group;
use crate::opening::open;
use crate::writer::Writer;
use crate::writer::from_engine;
use aggregate_hash::frame;
use engine::boolean::field::EAcc;
use engine::boolean::field::K;
use engine::boolean::field::eq_table;
use engine::boolean::opening::dot;
use engine::boolean::transcript::Challenger;
use flat_verify::claims::Claim;
use flat_verify::claims::Sample;
use flat_verify::pins::RegisteredPin;
use flat_verify::registered::Entry;
use flat_verify::registered::LOG_ENTRY_WORDS;
use rayon::prelude::*;

/// C2 as the prover holds it after its commitment.
pub type Folded = Committed;
/// Commits C2 as tree 2 and writes its root, then draws the point p2 and writes the sample's value v2.
pub fn commit(tr: &mut Writer, pin: &RegisteredPin, entries: &[Entry]) -> (Folded, Sample) {
    let (layout, folds) = (pin.fold_layout(), pin.folds);
    assert_eq!(entries.len(), 1 << layout.slot_bits);
    let code = [folds.log_inv_rate, folds.queries];
    let g = group(&pin.base, frame::C2, &layout, entries.len(), code);
    let mut words = vec![0; g.oracles[0].len() << folds.log_rows];
    let columns = words.par_chunks_mut(1 << folds.log_rows).zip(&g.oracles[0]);
    // Word c of entry z lies in row z mod 2^m1 of column c + 8 floor(z / 2^m1), so a column's number
    // gives the word in its low bits and the run of entries in its high bits.
    columns.for_each(|(column, number)| {
        let (high, word) = (number >> LOG_ENTRY_WORDS, number % (1 << LOG_ENTRY_WORDS));
        for (to, entry) in column.iter_mut().zip(&entries[high << folds.log_rows..]) {
            *to = entry[word]
        }
    });
    let committed = Committed::new(tr, layout, g, words);
    // The point p2 lists the entry's coordinates first, then those of the word within the entry.
    let slot = tr.challenges(layout.slot_bits);
    let word = tr.challenges(LOG_ENTRY_WORDS);
    // Each job sums the entries that share the high bits of their number.
    let (low, high) = slot.split_at(slot.len() / 2);
    let (low, high, words) = (eq_table(low), eq_table(high), eq_table(&word));
    let sum = |(entries, scale): (&[Entry], &_)| {
        let mut sums = [EAcc::default(); 1 << LOG_ENTRY_WORDS];
        for (entry, weight) in entries.iter().zip(&low) {
            for (sum, x) in sums.iter_mut().zip(entry) {
                sum.add_prod_k(*weight, K(*x))
            }
        }
        dot(&sums.map(EAcc::reduce), &words) * *scale
    };
    let parts = entries.par_chunks(low.len()).zip(&high);
    let value = parts.map(sum).collect::<Vec<_>>().into_iter().sum();
    tr.write(value);
    let down = |p: Vec<_>| p.into_iter().map(from_engine).collect();
    let sample = Sample { slot: down(slot), word: down(word), value: from_engine(value) };
    (committed, sample)
}
/// Opens C1 on the Boolean half's claim and C2 on its claims, in the order that the verifier takes them.
pub fn prove(
    tr: &mut Writer,
    pin: &RegisteredPin,
    c1: &Committed,
    first: &Claim,
    c2: &Folded,
    second: &[Claim],
) {
    let c1 = (c1, core::slice::from_ref(first));
    open(tr, &pin.base, c1, Some((c2, second)))
}
/// The round errors of the opening, and the sizes of the lists of C1 and C2.
pub struct Errors {
    /// Each line's name and its error in bits.
    pub lines: Vec<(String, f64)>,
    /// Log2 of the list size of C1 and of C2, in that order.
    pub log_lists: [f64; 2],
}
/// Computes the round errors of the opening of C1 and C2 for one parameter set.
pub fn errors(pin: &RegisteredPin) -> Errors {
    let (errors, log_fold_list) = errors_with(&pin.base, Some(pin.folds));
    Errors { lines: errors.lines, log_lists: [errors.log_list, log_fold_list] }
}
