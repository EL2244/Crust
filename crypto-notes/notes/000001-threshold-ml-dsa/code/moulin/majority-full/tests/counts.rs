//! What the benchmark counts beside the runs: the certificate, approvals of messages and of a move, and their store.
#[path = "support/counted.rs"]
mod counted;
mod support;

use counted::{Counted, run};
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting};
use moulin_majority_full::signer::Report;
use support::{Group, batch_bytes};

const SEEDS: Seeds = Seeds::Run(0);

/// The value of each row, and the count that stands behind it.
fn rows(run: Counted) -> impl Fn(&str) -> (f64, u64) {
    let rows = counted::rows("test", &Setting::default(), vec![run]);
    move |what| {
        let found = Vec::from_iter(rows.iter().filter(|row| row.what == what));
        assert_eq!(found.len(), 1, "{what}");
        (found[0].value, found[0].runs)
    }
}

/// On these seeds the certificate and each of the two signatures take one batch of 19 rounds and one session of 6.
#[test]
fn the_certificate_has_its_rows_and_counts_in_a_first_signature() {
    let row = rows(run((3, 4), false, (4, 4, 2), SEEDS));
    assert_eq!(
        ["rounds-certificate", "rounds-offline", "rounds-online"].map(&row),
        [(26., 1), (19., 2), (6., 2)]
    );
    let [first, certificate, later] =
        ["bytes-first", "bytes-certificate", "bytes-later"].map(|what| row(what).0);
    let near = |x: f64, y: f64| (x - y).abs() < 20_000.;
    assert!(near(certificate, later + Report::LENGTH as f64) && near(first, certificate + later));
    assert!(row("wall-first").0 > row("wall-certificate").0 + row("wall").0 / 2.);
    for what in ["in-bytes", "coordinator-bytes", "cpu-party", "cpu-coordinator"] {
        assert!(row(&format!("{what}-certificate")).0 > 0.);
    }
    assert_eq!(row("accept").1, 8);
    let mut bare = Meter::new(4);
    Group::seeded(3, 4, SEEDS, "old").reported(&mut bare);
    assert_eq!(row("rounds-keygen").0, bare.of(Phase::Keygen).rounds as f64);
}

/// A session calls a signer once at its opening and twice for each reply, and one that signs has no last reply.
#[test]
fn each_message_is_approved_online() {
    let run = run((3, 4), false, (4, 1, 2), SEEDS);
    let online = run.meter.of(Phase::Online).clone();
    let signed = rows(run)("bytes-online").1;
    let calls = online.begun + 2 * (online.rounds - signed);
    assert!(signed > 1);
    for signer in 0..3 {
        assert!((signed..=signed + 1).contains(&(online.busy[signer] - calls)), "signer {signer}");
    }
    assert_eq!(online.busy[3], 0);
}

/// At 7 of 10 nine parties prepare a packed batch in 20 rounds, and seven of them keep it.
#[test]
fn a_packed_run_certifies_on_its_own_set_and_seeds_and_helpers_approve_nothing() {
    let runs = [(); 2].map(|()| run((7, 10), true, (4, 4, 1), SEEDS));
    let [a, b] = runs.each_ref().map(|run| run.certificate.of(Phase::Online).sent.clone());
    assert!(a == b && runs[0].certificate.of(Phase::Offline).rounds == 1 + 20);
    assert_eq!(runs[0].meter.of(Phase::Online).busy.iter().filter(|&&calls| calls > 0).count(), 7);
}

/// Beside the approval a resharing calls a party once at its opening and twice for each reply.
#[test]
fn a_move_is_approved_on_the_meter() {
    let run = run((3, 4), false, (4, 4, 1), SEEDS);
    let busy = &run.meter.of(Phase::Reshare).busy;
    assert!(busy[3] == 0 && busy.iter().all(|calls| calls % 2 == 0), "{busy:?}");
}

#[test]
fn the_store_holds_the_key_file_and_three_hashes() {
    let run = run((3, 3), false, (4, 4, 1), SEEDS);
    let mut group = Group::seeded(3, 3, SEEDS, "old");
    group.reported(&mut Meter::new(3));
    let due = group.lasting_bytes() + batch_bytes(run.made.into()) + 12_723 + 3 * 64;
    assert_eq!(rows(run)("store").0, due as f64);
}
