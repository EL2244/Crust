//! Fixed seeds give fixed keys, messages and signatures on dealt masks.
use crate::common::{Source, dealt, keys};
use glaze_helped::Layout;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[test]
fn vector_dealt_runs_repeat() {
    let head = "Runs on dealt masks of tests/common on the fixed seeds of the harness under the label vectors: a key, a pool\n\
                on the engine, and blocks until one signs. The keys for 25 holders are dealt and the others are generated. A\n\
                transcript is the digest of all messages so far. Long values are given by their digests.";
    let v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/dealt.txt"), head);
    // The fourth run has deals that list nothing, and the fifth a tie in the count of runs and runs of two sizes.
    let runs = [(5, 11, 1, 4, 4), (7, 10, 2, 4, 5), (25, 11, 4, 3, 14), (5, 11, 2, 4, 4), (25, 11, 2, 7, 6)];
    repeat(v, &runs, 25);
}

#[test]
#[ignore = "two whole runs among 25 take over a minute"]
fn vector_dealt_runs_on_generated_keys_repeat() {
    let head = "Runs as in dealt.txt on both rows for 25 holders, with generated keys.";
    let v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/dealt-generated.txt"), head);
    repeat(v, &[(25, 11, 4, 6, 16), (25, 10, 6, 6, 16)], 26);
}

/// Keys for dealt_from holders or more are dealt.
fn repeat(mut v: Vectors, runs: &[(usize, u32, usize, usize, usize)], dealt_from: usize) {
    for &(n, cell, a, blocks, attempts) in runs {
        let (name, plan) = (format!("{n} holders, {cell} bits, {a} on a key"), dealt::plan(n, cell, a));
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("vectors"));
        let own = if n < dealt_from {
            let made = keys::generated(&mut meter, &plan, seeds);
            v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
            dealt::keys(&made.stores).unwrap()
        } else {
            dealt::dealt(&plan, seeds)
        };
        v.digest(&format!("{name}, public key"), &own[0].group().public.pk);
        v.bytes(&format!("{name}, kid"), &own[0].group().kid);
        let layout = Layout { blocks, attempts };
        let mut run = dealt::pool(&mut meter, &own, layout, Source::Engine, seeds, 0, &|_, _| {}).unwrap();
        for (what, value) in ["pid", "lst", "tr", "tr'"].iter().zip(run.coordinator.names()) {
            v.bytes(&format!("{name}, {what}"), value);
        }
        v.bytes(&format!("{name}, transcript with the pool"), &meter.transcript());
        let sig = run.sign(&mut meter, (1 << (n / 2 + 1)) - 1, b"vectors", b"a message").unwrap();
        v.text(&format!("{name}, blocks used"), &run.next.to_string());
        v.bytes(&format!("{name}, transcript with the signature"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
    }
    v.finish();
}
