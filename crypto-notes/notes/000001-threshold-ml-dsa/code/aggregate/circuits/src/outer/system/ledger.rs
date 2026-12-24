//! The ledger of a kind: its rounds in the order of the protocol, and the runs of challenges charged as one.
use super::super::keccak_layers;
use super::super::linear_check;
use super::*;

/// The round errors of a kind's proof, in the order of the protocol.
pub fn ledger(k: &Kind) -> Ledger {
    if k.params.outer_class().is_some() {
        let found = super::super::ledger::outer_analysis(&k.params);
        return Ledger::outer(&k.params, super::super::ledger::FIELD_BITS, found);
    }
    let mut l = Ledger::new(&k.params);
    if k.params.last() {
        // The format near category 3: the binding sample, the Keccak layers over the smaller field with
        // grinding, and the ring switch between the two fields.
        l.binding_sample();
        keccak_layers::front::ledger_slices(&k.params.lay, &mut l, true);
        l.switch_level3();
    } else {
        keccak_layers::weights::ledger(&k.params.lay, &mut l);
        linear_check::ledger(&k.params.lay, &mut l);
    }
    rows::ledger(&mut l, &k.params.lay);
    if k.params.last() {
        // The batching challenge is drawn in one run with the selectors, the statement point and the
        // opening's batching challenges, with no message between them, so their errors add to its list.
        let run = 2f64.powi(k.params.lay.sl as i32 - 1) + 8.0 + l.l0();
        l.round_list(
            "m3 with the selector, the statement point and the other batching challenges (one run)",
            run,
            1.0,
        )
    }
    l.opening();
    l
}

/// The runs of challenges of a proof in the inner format, with no message of the prover inside a run: the ring
/// switch and the row point; the selectors, the statement point and the opening's batching challenges.
pub const RUNS: &[&[&str]] = &[&["lin: ring switch", "row point"], BATCHED];
/// The run of the ring switch and the row point in the format near category 3.
pub const LEVEL3_RUN: &[&str] = &["two-field ring switch", "row point"];
/// The selectors, the statement point and the opening's batching challenges. The batching line of the format
/// near category 3 already holds them, since its degree covers them.
pub const BATCHED: &[&str] = &["selector ", "statement point", "opening batch m"];
/// ledger's lines with each run charged as one line. In the format near category 3 the batching line
/// alone charges the selectors, the statement point and the batching challenges.
pub fn ledger_runs(k: &Kind) -> Ledger {
    let mut l = ledger(k);
    // The outer format's lines are one a round already.
    if k.params.outer_class().is_some() {
    } else if k.params.last() {
        l.lines.retain(|(n, _)| !BATCHED.iter().any(|p| n.starts_with(p)));
        l.charge_runs(&[LEVEL3_RUN]);
    } else {
        l.charge_runs(RUNS);
    }
    l
}
