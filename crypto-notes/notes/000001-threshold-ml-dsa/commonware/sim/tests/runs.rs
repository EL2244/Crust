//! Whole runs, each claim beside a control.
use chain_sim::{
    context::{Context, Host, Runtime},
    cpu::{self, Charge, Cores, Units},
    fabric::Fabric,
    forms::{ALL, BlsSeed, Ed25519Lists, Form, Freshet, MemberOf, MlDsaLists, PreparedLists, SideSigner},
    node::{self, BURST, Beside, Service, Setup, Timers},
    probe::{Final, OnFinal, Probe, one_chain},
    report::{self, Cell as Cells, command},
    run::{Fault, Outcome, Scenario, drive, real, simulated},
    store::Store,
    table::Table,
    wire::{Control, Links},
};
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_runtime::{Clock, Runner, Spawner, Supervisor, deterministic};
use commonware_utils::channel::mpsc;
use harness::Row;
use std::{
    cell::Cell,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    time::{Duration, UNIX_EPOCH},
};

fn table() -> Table {
    Table::read(include_str!("../costs.txt"))
}

fn scenario(n: usize) -> Scenario {
    Scenario { window: Duration::from_secs(4), ..Scenario::new(n, 10_000) }
}

fn charged<F: Form>(scenario: &Scenario) -> Outcome {
    let (units, costs) = table().get::<F>(scenario);
    let outcome = simulated::<F>(scenario, Charge::Table(units), costs);
    assert!(outcome.one_chain && outcome.blocked == 0);
    outcome
}

#[test]
fn with_no_charge_a_view_takes_two_delays_and_finality_three() {
    let outcome = simulated::<Ed25519Lists>(&scenario(4), Charge::Nothing, Default::default());
    assert!((9.8..10.1).contains(&outcome.rate), "{outcome:?}");
    assert!((149.0..153.0).contains(&outcome.latency[0]), "{outcome:?}");
}

#[test]
fn a_seed_repeats_a_run() {
    let first = charged::<MlDsaLists>(&scenario(4));
    assert_eq!(first, charged::<MlDsaLists>(&scenario(4)));
    assert_ne!(first, charged::<MlDsaLists>(&Scenario { seed: 2, ..scenario(4) }));
}

#[test]
fn a_slowed_scheme_is_noticed() {
    let slow = Scenario { slow: Duration::from_millis(5), ..scenario(4) };
    let (plain, slow) = (charged::<BlsSeed>(&scenario(4)), charged::<BlsSeed>(&slow));
    assert!(slow.rate < 0.93 * plain.rate && slow.latency[0] > plain.latency[0] + 9.0, "{plain:?} {slow:?}");
}

#[test]
fn a_slowed_scheme_is_noticed_in_real_time() {
    let plain = Scenario { cores: 1, ..scenario(4) };
    let slow = Scenario { slow: Duration::from_millis(30), ..plain.clone() };
    let (plain, slow) = (real::<Ed25519Lists>(&plain), real::<Ed25519Lists>(&slow));
    assert!(plain.one_chain && slow.one_chain && (plain.cpu > 0.0 || !cfg!(target_os = "linux")));
    assert!(slow.rate < 0.9 * plain.rate && slow.latency[0] > plain.latency[0] + 30.0, "{plain:?} {slow:?}");
}

#[test]
fn f_silent_validators_slow_the_chain_and_one_more_stops_it() {
    let with =
        |fault| charged::<MlDsaLists>(&Scenario { fault, warm: Duration::from_secs(7), ..scenario(4) });
    let silent = with(Fault::SilentRow);
    assert!(silent.blocks > 20 && silent.empty > 5, "{silent:?}");
    assert_eq!(with(Fault::TooManySilent).blocks, 0);
}

#[test]
fn an_outsider_stops_leaders_in_turn_and_not_drawn_leaders() {
    let flood = Scenario { fault: Fault::Flood, ..scenario(10) };
    assert_eq!(charged::<MlDsaLists>(&flood).blocks, 0);
    assert!(charged::<PreparedLists>(&flood).blocks > 10);
}

#[test]
fn the_relay_takes_the_lists_off_the_certificate_channel() {
    fn check<F: Form>() {
        let whole = charged::<F>(&scenario(10));
        let announced = charged::<F>(&Scenario { relay: Some(Default::default()), ..scenario(10) });
        assert!(whole.sent[1] / whole.rate > 2.0 * 9.0 * 7.0 * 3309.0 * 0.97, "{whole:?}");
        assert!(
            announced.sent[1] / announced.rate < 10_000.0 && announced.rate > 0.97 * whole.rate,
            "{announced:?}"
        );
    }
    check::<MlDsaLists>();
    check::<PreparedLists>();
}

#[test]
fn a_list_with_one_honest_holder_is_pulled() {
    let relay = Scenario { relay: Some(Default::default()), ..scenario(10) };
    let (calm, held) = (charged::<MlDsaLists>(&relay), Scenario { fault: Fault::OneHolder, ..relay });
    let held = charged::<MlDsaLists>(&held);
    assert!(
        held.blocks > 5 && held.sent[1] / held.rate > 1.5 * calm.sent[1] / calm.rate,
        "{calm:?} {held:?}"
    );
}

/// A run beside a service that works this many nanoseconds on each final block.
fn echoed(work: u64) -> Outcome {
    let (units, costs) = table().get::<MlDsaLists>(&scenario(4));
    WORK.set(work);
    simulated::<Echo>(&scenario(4), Charge::Table(units), costs)
}

#[test]
fn a_service_that_tells_its_peers_lags_one_delay_behind_finality() {
    let outcome = echoed(0);
    assert!(
        outcome.served == 1.0 && outcome.lag[1].iter().all(|lag| (45.0..70.0).contains(lag)),
        "{outcome:?}"
    );
    assert!(charged::<MlDsaLists>(&scenario(4)).lag[0].is_empty());
}

#[test]
fn blocks_that_no_result_serves_are_counted() {
    // The work on one block takes longer than the run.
    let outcome = echoed(30_000_000_000);
    let all = outcome.lag[0].len() as u64;
    assert!(all > 0 && outcome.unserved == [all; 2], "{outcome:?}");
}

#[test]
fn the_root_signs_batches_that_are_not_packed() {
    let long = Scenario { warm: Duration::from_secs(1), window: Duration::from_secs(10), ..scenario(4) };
    let outcome = simulated::<SideSigner<false, true>>(&long, Charge::Measured, Default::default());
    assert!(outcome.rooted > 0 && outcome.dropped == 0, "{outcome:?}");
}

/// A run beside a root whose span is set to this many ms.
fn rooted(span: u64) -> Outcome {
    let scenario = Scenario { window: Duration::from_millis(span), ..scenario(4) };
    simulated::<SideSigner<false, true>>(&scenario, Charge::Nothing, Default::default())
}

#[test]
fn the_span_holds_both_signatures_of_the_root() {
    // They take about 6 s, and each costs a validator 1.7 MB.
    let held = rooted(4000);
    let span = held.span / 1e3;
    assert!((5.0..9.0).contains(&span) && held.sent[5] * span > 3.3e6 && held.rooted == 16, "{held:?}");
    let long = rooted(10_000);
    assert!((long.span - 10_000.0).abs() < 1.0 && long.rooted == 16, "{long:?}");
}

#[test]
fn beside_mute_leaders_the_span_holds_them_too_and_ends_with_a_turn() {
    // The warm-up ends while a mute leader holds up the chain. The three honest validators send 2.3 MB for each.
    for seed in 1..=4 {
        let mute = Scenario { fault: Fault::Mute, seed, ..scenario(4) };
        let held = simulated::<SideSigner<false, true>>(&mute, Charge::Nothing, Default::default());
        assert!(held.sent[5] * held.span / 1e3 > 4.5e6 && held.unrooted == 0, "{held:?}");
        assert_eq!(held.blocks % 3, 0, "{held:?}");
    }
}

#[test]
fn beside_mute_leaders_a_late_root_does_not_cut_the_last_turn() {
    // The wait for cards ends at about three times these spans, which falls inside a turn.
    for span in [1500, 2000, 2200] {
        let mute = Scenario { fault: Fault::Mute, window: Duration::from_millis(span), ..scenario(4) };
        let held = simulated::<SideSigner<false, true>>(&mute, Charge::Nothing, Default::default());
        assert!(!held.cut && held.span > 3.0 * span as f64 + 1.0, "{held:?}");
        assert_eq!(held.blocks % 3, 0, "{held:?}");
    }
}

#[test]
fn a_signer_that_is_launched_late_knows_the_newest_block() {
    // If it had to wait for the next block, the first keys would come four views after that block.
    let first = |warm| {
        let times = (Duration::from_millis(warm), Duration::from_millis(300));
        let scenario = Scenario { warm: times.0, window: times.1, ..scenario(4) };
        simulated::<SideSigner<false, true>>(&scenario, Charge::Nothing, Default::default()).lag[0][0]
    };
    let lags = (first(3000), first(3050));
    assert!(lags.0.min(lags.1) < 375.0, "{lags:?}");
}

#[test]
fn signers_that_hold_different_blocks_at_the_launch_keep_their_first_keys() {
    // The launches cover the time of one block. In some a coordinator holds a block less than its signer.
    for warm in (1260..1400).step_by(20) {
        let times = (Duration::from_millis(warm), Duration::from_millis(500));
        let scenario =
            Scenario { links: Links::five_regions(1000), warm: times.0, window: times.1, ..scenario(5) };
        let outcome = simulated::<SideSigner<false, true>>(&scenario, Charge::Nothing, Default::default());
        assert_eq!(outcome.rooted + outcome.unrooted, 25, "{warm} {outcome:?}");
    }
}

#[test]
fn cards_with_no_root_do_not_hold_the_span() {
    let plain = simulated::<SideSigner<false, false>>(&scenario(4), Charge::Nothing, Default::default());
    assert!((plain.span - 4000.0).abs() < 1.0 && plain.unrooted == 0 && plain.served > 0.9, "{plain:?}");
}

#[test]
fn cards_that_the_root_signs_after_the_span_do_not_count() {
    let short = rooted(1500);
    assert!(short.rooted == 0 && short.unrooted == 16 && (short.span - 4500.0).abs() < 2.0, "{short:?}");
}

#[test]
fn a_span_that_lacks_work_of_the_root_is_noticed() {
    let lacks = |form, fault, rooted, unrooted| {
        let cell = Cells { form, scenario: Scenario { fault, ..scenario(4) }, clock: report::Clock::Timed };
        cell.lacks_root(&Outcome { blocks: 1, rooted, unrooted, ..Outcome::default() })
    };
    let root = "rooted-side-signer";
    assert!(
        lacks(root, Fault::Calm, 0, 0) && lacks(root, Fault::Calm, 12, 4) && lacks(root, Fault::Stop, 0, 4)
    );
    assert!(!lacks(root, Fault::Calm, 16, 0) && !lacks(root, Fault::Stop, 12, 4));
    assert!(!lacks("side-signer", Fault::Calm, 0, 0));
}

#[test]
#[should_panic(expected = "had not signed")]
fn a_cell_whose_span_is_too_short_for_the_root_fails() {
    let scenario = Scenario { window: Duration::from_millis(1500), ..scenario(4) };
    Cells { form: "rooted-side-signer", scenario, clock: report::Clock::Timed }.run(&table());
}

#[test]
fn a_cell_whose_span_was_held_open_passes_and_prints_it() {
    let scenario = Scenario { window: Duration::from_secs(6), ..scenario(4) };
    let cell = Cells { form: "rooted-side-signer", scenario, clock: report::Clock::Timed };
    let outcome = [Outcome { span: 7500.0, rooted: 20, ..cell.run(&table()) }];
    let rows = |cell: &Cells| -> Vec<f64> {
        let of_root = |row: &Row| ["span", "rooted-cards"].contains(&&row.what[..]);
        cell.rows(&outcome, None).into_iter().filter(of_root).map(|row| row.value).collect()
    };
    assert_eq!(rows(&cell), [7500.0, 20.0]);
    assert!(rows(&Cells { form: "side-signer", ..cell }).is_empty());
}

#[test]
fn a_percentile_of_lags_stands_between_their_median_and_their_maximum() {
    let cell = Cells { form: "side-signer", scenario: scenario(4), clock: report::Clock::Timed };
    let lags = |from: u32, step: f64| (from..from + 10).map(|i| f64::from(i) * step).collect::<Vec<_>>();
    let repeat = |from| Outcome {
        blocks: 10,
        rate: 1.0,
        lag: [lags(from, 1.0), lags(from, 2.0)],
        ..Outcome::default()
    };
    let rows = cell.rows(&[repeat(11), repeat(1)], None);
    let row = |what: &str| {
        let row = rows.iter().find(|row| row.what == what).expect("a row");
        (row.stat, [row.low, row.value, row.high].map(|ms| (ms * 4.0).round() / 4.0))
    };
    assert_eq!(row("service-lag"), ("median", [5.75, 10.5, 15.25]));
    assert_eq!(row("service-lag-p90"), ("p90", [10.5, 19.0, 20.0]));
    assert_eq!(row("service-lag-median-validator-p90"), ("p90", [21.0, 38.0, 40.0]));
}

#[test]
fn unserved_blocks_of_one_repeat_show_in_the_rows() {
    let cell = Cells { form: "side-signer", scenario: scenario(4), clock: report::Clock::Timed };
    let lag = [vec![1.0], vec![1.0]];
    let repeat =
        |unserved| Outcome { blocks: 1, rate: 1.0, lag: lag.clone(), unserved, ..Outcome::default() };
    let rows = cell.rows(&[repeat([0, 0]), repeat([3, 6]), repeat([0, 0])], None);
    let counts = rows.iter().filter(|row| row.what.starts_with("service-unserved"));
    let counts: Vec<_> = counts.map(|row| (row.stat, row.runs, [row.low, row.value, row.high])).collect();
    assert_eq!(counts, [("mean", 3, [0.0, 1.0, 3.0]), ("mean", 3, [0.0, 2.0, 6.0])]);
}

#[test]
fn bytes_count_only_for_peers_that_run() {
    let silent = Scenario { fault: Fault::SilentRow, window: Duration::from_secs(6), ..scenario(10) };
    let outcome = simulated::<SideSigner<true, false>>(&silent, Charge::Measured, Default::default());
    let kept = simulated::<SideSigner<false, false>>(&silent, Charge::Measured, Default::default());
    // Each signature of 3.3 kB goes from its coordinator to six peers, and seven validators share the sum.
    let spread = (outcome.sent[5] / outcome.rate - kept.sent[5] / kept.rate) / outcome.served;
    assert!((2500.0..3300.0).contains(&spread), "{spread}");
}

#[test]
fn one_holder_notarizes_at_each_size() {
    let held = Scenario { fault: Fault::OneHolder, ..scenario(8) };
    let held = simulated::<MlDsaLists>(&held, Charge::Measured, Default::default());
    assert!(held.blocks > 16 && held.empty == 0, "{held:?}");
}

#[test]
#[should_panic(expected = "passed the views")]
fn a_run_ends_within_its_table() {
    let scenario = Scenario { window: Duration::from_secs(75), ..scenario(4) };
    Cells { form: "prepared-lists", scenario, clock: report::Clock::Table }.run(&table());
}

#[test]
#[should_panic(expected = "have ended")]
fn a_panic_ends_a_run_in_real_time() {
    let links = Links::new(Duration::from_millis(1), 1000);
    // The run ends at the panic, so the long window only serves a busy machine.
    real::<Freshet<false>>(&Scenario { links, window: Duration::from_secs(300), ..scenario(4) });
}

#[test]
fn leaders_that_never_propose_cost_a_timeout_each() {
    let with =
        |fault| charged::<MlDsaLists>(&Scenario { fault, window: Duration::from_secs(8), ..scenario(10) });
    for fault in [Fault::Mute, Fault::Stop] {
        let outcome = with(fault);
        assert!((3000.0..4000.0).contains(&outcome.gap) && outcome.blocks > 0, "{}", outcome.gap);
    }
    assert!(with(Fault::SilentRow).gap < 1000.0);
}

#[test]
fn rates_beside_leaders_that_never_propose_span_whole_turns() {
    let rate = |(warm, window)| {
        let (warm, window) = (Duration::from_millis(warm), Duration::from_millis(window));
        charged::<MlDsaLists>(&Scenario { fault: Fault::Mute, warm, window, ..scenario(10) }).rate
    };
    // A block at an end of the span may reach some validators just outside it, which is one block in 21.
    let mut rates = [
        (3000, 8500),
        (3000, 9500),
        (3000, 11_500),
        (4300, 8500),
        (4500, 8500),
        (4500, 10_500),
        (4700, 10_500),
    ]
    .map(rate);
    rates.sort_by(f64::total_cmp);
    assert!(rates[6] / rates[0] < 1.11, "{rates:?}");
}

/// A cell of ten validators, three of them mute, so that a turn takes 3.9 s, of which 3.3 s bring no block.
fn beside_mute_leaders(warm: u64, window: u64) -> Outcome {
    let (warm, window) = (Duration::from_millis(warm), Duration::from_millis(window));
    let scenario = Scenario { fault: Fault::Mute, warm, window, ..scenario(10) };
    Cells { form: "list-certificate", scenario, clock: report::Clock::Table }.run(&table())
}

#[test]
fn a_short_span_beside_mute_leaders_waits_for_its_first_block() {
    // After a warm-up of 3 s a block follows within 1 s, and after the others only in about 3 s.
    let whole = beside_mute_leaders(3000, 2500).rate;
    for warm in [4600, 5000] {
        let rate = beside_mute_leaders(warm, 2500).rate;
        assert!((rate / whole - 1.0).abs() < 0.2, "{rate} {whole}");
    }
}

#[test]
fn a_short_span_beside_mute_leaders_waits_for_its_last_turn() {
    // The turn ends 2.4 s after the span of 1.5 s.
    assert_eq!(beside_mute_leaders(3000, 1500).blocks, 7);
}

#[test]
#[should_panic(expected = "met its limit")]
fn a_cell_whose_span_ends_inside_a_turn_fails() {
    beside_mute_leaders(3000, 1000);
}

#[test]
#[should_panic(expected = "met its limit")]
fn a_cell_whose_span_begins_inside_a_turn_fails() {
    beside_mute_leaders(4600, 1000);
}

#[test]
#[should_panic(expected = "met its limit")]
fn a_cell_whose_first_block_comes_after_two_spans_fails() {
    // It comes after 3.2 s.
    beside_mute_leaders(4600, 1500);
}

#[test]
#[should_panic(expected = "met its limit")]
fn a_cell_whose_span_lies_between_two_blocks_inside_a_turn_fails() {
    beside_mute_leaders(4600, 400);
}

#[test]
#[should_panic(expected = "have ended")]
fn a_panic_in_the_model_of_links_ends_a_run_in_real_time() {
    real::<Ed25519Lists>(&Scenario { links: Links::new(Duration::from_millis(1), 0), ..scenario(4) });
}

#[test]
fn a_table_with_no_units_is_not_whole() {
    let text = include_str!("../costs.txt");
    let without = |word| text.lines().filter(|line| !line.starts_with(word)).collect::<Vec<_>>().join("\n");
    assert!(table().has_units());
    assert!(!Table::read(&without("units")).has_units() && !Table::read(&without("library")).has_units());
}

#[test]
fn the_smallest_committee_gives_a_line_of_costs() {
    let mut measured = Table::default();
    measured.fill(&[(<PreparedLists>::NAME, 4)], 1);
    let lines = measured.rows().into_iter().filter(|row| row.design == <PreparedLists>::NAME);
    let values: Vec<f64> = lines.map(|row| row.value).collect();
    assert!(values.len() == 12 && values.iter().all(|value| value.is_finite()), "{values:?}");
}

#[test]
fn two_chains_are_noticed() {
    let block = |height, digest| Final { height, digest: vec![digest], proposed: 0, received: 0 };
    let (chain, fork, gap) =
        ([block(1, 1), block(2, 2)], [block(1, 1), block(2, 3)], [block(1, 1), block(3, 3)]);
    assert!(one_chain([&chain[..], &chain[..1]].into_iter()));
    assert!(!one_chain([&chain[..], &fork[..]].into_iter()));
    assert!(!one_chain([&gap[..]].into_iter()));
}

#[test]
fn rows_hold_the_bytes_that_the_formats_give() {
    let words =
        "n=4 form=threshold-bls-seed,list-certificate,side-signer+ clock=table,timed seconds=5 threads=2";
    let rows = command(&words.split(' ').map(String::from).collect::<Vec<_>>());
    let values = |design: &str, what: &str| -> Vec<f64> {
        rows.iter().filter(|row| row.design == design && row.what == what).map(|row| row.value).collect()
    };
    let near = |values: Vec<f64>, count, value: f64, within| {
        assert!(
            values.len() == count && values.iter().all(|v| (v / value - 1.0).abs() < within),
            "{values:?}"
        );
    };
    // Two votes go to three peers: kind, epoch, view, parent, digest, signer and signature.
    near(values("list-certificate", "chain-bytes-block-votes"), 2, 6.0 * (5 + 48 + 3309) as f64, 0.03);
    near(values("threshold-bls-seed", "chain-bytes-block-votes"), 2, 6.0 * (5 + 32 + 96) as f64, 0.03);
    let rate = values("list-certificate", "block-rate");
    near(vec![rate[1]], 1, rate[0], 0.1);
    near(values("list-certificate", "chain-rate"), 2, 1.0, 0.1);
    near(values("side-signer", "service-share"), 1, 1.0, 0.1);
    // A leader sends its block to three peers in one view of four, and two lists of three votes go to three.
    let (block, lists) = (0.75 * 100_100.0, 18.0 * 3309.0);
    near(values("list-certificate", "chain-bytes-block"), 2, block + 6.0 * 3362.0 + lists, 0.03);
    // On the timed clock a span of about 47 blocks can hold one block more or less in each of the two forms.
    // Tests on the timed and real clocks rest on measured time, so they need a quiet machine.
    let ratio = values("list-certificate", "chain-bytes");
    near(ratio[..1].to_vec(), 1, 2.02, 0.03);
    near(ratio, 2, 2.02, 0.05);
    let cpu = values("threshold-bls-seed", "chain-cpu-block");
    assert!((4.0..6.0).contains(&cpu[0]), "two signatures and two certificates take 4.4 ms: {cpu:?}");
}

#[test]
fn verifications_are_charged() {
    let (units, costs) = table().get::<MlDsaLists>(&scenario(4));
    let cpu = |verify| {
        simulated::<MlDsaLists>(&scenario(4), Charge::Table(Units { verify, ..units }), costs.clone())
    };
    let (free, slow) = (cpu(0.0), cpu(1e6));
    // A validator checks its own two votes and, at most, two votes of each of three peers.
    let checks = slow.cpu / slow.rate - free.cpu / free.rate;
    assert!((5.9..8.2).contains(&checks), "{checks}");
}

#[test]
fn a_late_signature_serves_the_blocks_of_silent_coordinators() {
    let silent = Scenario { fault: Fault::SilentRow, window: Duration::from_secs(6), ..scenario(10) };
    let mut outcome = simulated::<SideSigner<false, false>>(&silent, Charge::Measured, Default::default());
    outcome.lag[0].sort_by(f64::total_cmp);
    let (lags, share) = (&outcome.lag[0], outcome.served);
    assert!((0.6..0.8).contains(&share) && outcome.unserved[0] == 0, "{outcome:?}");
    assert!(lags.len() as u64 >= outcome.blocks - 1 && lags[lags.len() * 9 / 10] > 2.0 * lags[0], "{lags:?}");
}

#[test]
fn lags_that_are_cut_at_the_median_validator_are_counted() {
    // The span ends inside a burst of blocks, and the three mute leaders who follow hold the chain for 6 s.
    let (leader, certification) = (Duration::from_secs(2), Duration::from_secs(3));
    let (timers, warm) = (Timers { leader, certification, ..Timers::default() }, Duration::from_millis(7300));
    let scenario = Scenario { fault: Fault::Mute, timers, warm, ..scenario(10) };
    let kept = simulated::<SideSigner<false, false>>(&scenario, Charge::Nothing, Default::default());
    let spread = simulated::<SideSigner<true, false>>(&scenario, Charge::Nothing, Default::default());
    let cut = kept.lag[1].iter().filter(|lag| (5000.0..6000.0).contains(*lag)).count() as f64;
    let cell = Cells { form: "side-signer", scenario, clock: report::Clock::Timed };
    let counts = |outcome| -> Vec<f64> {
        let rows = cell.rows(&[outcome], None).into_iter();
        rows.filter(|row| row.what.starts_with("service-unserved")).map(|row| row.value.round()).collect()
    };
    assert!(cut > 0.0, "{kept:?}");
    assert_eq!([counts(kept), counts(spread)], [[0.0, cut], [0.0, 0.0]]);
}

#[test]
fn the_table_holds_each_form_at_each_size() {
    let sizes = [4, 10, 25, 37, 50, 64, 100];
    let lines = ALL.iter().filter(|form| form.tabled).flat_map(|form| sizes.map(|n| (form.name, n)));
    assert!(table().holds(&lines.collect::<Vec<_>>()) && !table().holds(&[(BlsSeed::NAME, 5)]));
}

#[test]
fn settings_give_their_own_names() {
    let row = |words: &str| command(&words.split(' ').map(String::from).collect::<Vec<_>>())[0].json();
    let name = |words| row(words).split("\"what\"").next().map(String::from);
    assert_ne!(name("form=bls-aggregate seconds=1"), name("form=bls-aggregate seconds=2"));
}

#[test]
#[should_panic(expected = "lacks a line")]
fn a_table_of_another_machine_is_not_filled() {
    command(&["n=5".to_string()]);
}

#[test]
#[should_panic(expected = "no form is named")]
fn an_unknown_form_is_refused() {
    command(&["form=bls".to_string()]);
}

#[test]
#[should_panic(expected = "unknown word")]
fn an_unknown_word_is_refused() {
    command(&["repeat=9".to_string()]);
}

#[test]
fn a_send_waits_for_the_work_before_it() {
    let lag = |work: u64| echoed(work).lag[1][5];
    assert!((48.0..52.0).contains(&lag(0)) && (68.0..72.0).contains(&lag(20_000_000)));
    APART.set(true);
    let apart = lag(20_000_000);
    assert!((68.0..72.0).contains(&apart), "work in another task counts too: {apart}");
    APART.set(false);
    // With this much work a send is always pending, also when the run ends.
    assert!(lag(110_000_000) > 158.0);
}

thread_local! {
    static WORK: Cell<u64> = const { Cell::new(0) };
    static APART: Cell<bool> = const { Cell::new(false) };
}

/// Lists with a service that works for a while on each final block and then tells all peers its height.
struct Echo;

impl Form for Echo {
    const NAME: &'static str = "echo";
    const LATTICE: bool = true;
    const LAYOUT: Option<chain_sim::forms::Cut> = None;
    const SHARED: Option<bool> = None;
    type Hasher = <MlDsaLists as Form>::Hasher;
    type Scheme = <MlDsaLists as Form>::Scheme;
    type Elector = <MlDsaLists as Form>::Elector;
    type Handshake = <MlDsaLists as Form>::Handshake;

    fn committee(n: u32, seed: u64) -> Vec<MemberOf<Self>> {
        let start = |Beside { context, channel: (mut sender, mut receiver), probe, .. }| -> OnFinal<_> {
            let (finals, mut heights) = mpsc::unbounded_channel::<u64>();
            context.child("teller").spawn(|context| async move {
                while let Some(height) = heights.recv().await {
                    let work = || async { cpu::charge_time(WORK.get()) };
                    match APART.get() {
                        true => context.child("worker").spawn(move |_| work()).await.unwrap(),
                        false => work().await,
                    }
                    sender.send(Recipients::All, height.to_be_bytes().to_vec(), false);
                }
            });
            context.spawn(|context| async move {
                while let Ok((_, height)) = receiver.recv().await {
                    let height = u64::from_be_bytes(height.as_ref().try_into().unwrap());
                    probe.served.lock().push((height, context.host().fabric.now()));
                }
            });
            Arc::new(move |height, _| finals.send(height).unwrap())
        };
        let mut members = MlDsaLists::committee(n, seed);
        for member in &mut members {
            member.service = Some(Service { most: 8, burst: BURST, covers: false, start: Box::new(start) });
        }
        members
    }

    fn elector() -> Self::Elector {
        MlDsaLists::elector()
    }
}

#[test]
fn the_table_survives_writing_and_reading() {
    assert_eq!(Table::read(&table().write()), table());
}

fn fabric(context: &deterministic::Context, n: usize) -> Arc<Fabric> {
    let clock = context.child("clock");
    let clock = move || clock.current().duration_since(UNIX_EPOCH).unwrap().as_nanos() as u64;
    let fabric = Fabric::new(Links::new(Duration::from_millis(20), 1000), n, 0, clock);
    drive(context.child("links"), fabric.clone());
    fabric
}

fn runner() -> deterministic::Runner {
    deterministic::Runner::new(deterministic::Config::new().with_cycle(Duration::from_nanos(1)))
}

#[test]
fn tasks_queue_for_cores() {
    for (cores, ms) in [(1, 30), (2, 20), (3, 10)] {
        runner().start(|context| async move {
            let fabric = fabric(&context, 1);
            let cores = Cores::new(cores, Charge::Table(Units::default()), fabric.clone());
            let work = || async {
                cpu::charge_time(10_000_000);
                cpu::pay().await;
            };
            let tasks: Vec<_> = (0..3).map(|_| cores.task(work(), false)).collect();
            let tasks: Vec<_> = tasks.into_iter().map(|task| context.child("task").spawn(|_| task)).collect();
            futures::future::join_all(tasks).await;
            assert_eq!(fabric.now() / 1_000_000, ms);
            assert_eq!(cores.used().0, 30_000_000);
        });
    }
}

#[test]
fn loss_slows_whole_lists_where_windows_shrink() {
    let rate = |window, loss| {
        let links = Links { window, loss, ..Links::new(Duration::from_millis(50), 1000) };
        let (warm, window) = (Duration::from_secs(10), Duration::from_secs(10));
        let scenario = Scenario { links, warm, window, ..Scenario::new(10, 1000) };
        [charged::<BlsSeed>(&scenario).rate, charged::<MlDsaLists>(&scenario).rate]
    };
    let (calm, open, kept) =
        (rate(Control::Kept, 0), rate(Control::Open, 10_000), rate(Control::Kept, 10_000));
    assert!(calm[1] > 0.95 * calm[0] && open[1] > 0.7 * open[0], "{calm:?} {open:?}");
    assert!(kept[0] > 0.7 * calm[0] && kept[1] < 0.4 * kept[0], "{kept:?}");
}

#[test]
fn a_late_validator_reads_one_certificate_with_each_past_block() {
    let (warm, window) = (Duration::from_secs(20), Duration::from_secs(20));
    let late = Scenario { fault: Fault::Late, warm, window, ..Scenario::new(10, 1000) };
    let each = |outcome: Outcome| outcome.joined.map(|[_, blocks, _, past]| past / blocks).expect("it joins");
    let (bls, lists) = (each(charged::<BlsSeed>(&late)), each(charged::<MlDsaLists>(&late)));
    assert!((1000.0..1700.0).contains(&bls), "{bls}");
    assert!((7.0 * 3309.0..1.4 * 7.0 * 3309.0).contains(&lists), "{lists}");
    assert_eq!(charged::<BlsSeed>(&scenario(4)).joined, None);
}

/// A leader whose block fails the application's test gets no notarization, since the test comes before the vote.
#[test]
fn a_block_that_fails_the_test_is_not_notarized() {
    // Gives the certificates that the validators saw, and the nullifications among them.
    let run = |payloads: [usize; 4]| {
        runner().start(|context| async move {
            let fabric = fabric(&context, 4);
            let seen = Arc::new(AtomicUsize::new(0));
            let probes: Vec<Arc<Probe>> = (0..4).map(|_| Arc::default()).collect();
            for index in 0..4 {
                let cores = Cores::new(1, Charge::Nothing, fabric.clone());
                let host =
                    Host { index, fabric: fabric.clone(), cores, store: Store::new(fabric.clone(), 0) };
                let seen = seen.clone();
                let setup = Setup {
                    member: Ed25519Lists::committee(4, 0).remove(index),
                    elector: Ed25519Lists::elector(),
                    relay: None,
                    open: Arc::default(),
                    payload: payloads[index],
                    timers: Timers::default(),
                    keep: 10_000,
                    probe: probes[index].clone(),
                    only: None,
                    observer: Some(Arc::new(move |_, _| {
                        seen.fetch_add(1, Relaxed);
                    })),
                };
                let context = context.child("validator").with_attribute("index", index);
                let context = Context::new(Runtime::Simulated(context), host);
                context.spawn(move |context| node::run(context, setup, 3, async {}));
            }
            context.sleep(Duration::from_secs(20)).await;
            (seen.load(Relaxed), probes.iter().map(|probe| probe.empty.lock().len()).sum::<usize>())
        })
    };
    // Each validator accepts its own size alone, and three or four can read the two smallest.
    let (seen, empty) = run([1000, 999, 998, 997]);
    assert!(empty > 20 && seen == empty, "{seen} {empty}");
    let (seen, empty) = run([1000; 4]);
    assert!(seen > empty + 100, "{seen} {empty}");
}

#[test]
fn the_dealer_of_freshet_gives_the_views_that_a_chain_gives() {
    for n in 4..=128 {
        assert!(Freshet::<false>::views(n) >= 4 * n as usize, "{n}");
    }
}

/// How other tests can use the parts: a partition, and a restart on the same store.
#[test]
fn the_chain_outlives_a_partition_and_a_restart() {
    runner().start(|context| async move {
        let fabric = fabric(&context, 4);
        let hosts: Vec<(Host, Arc<Probe>)> = (0..4)
            .map(|index| {
                let cores = Cores::new(1, Charge::Nothing, fabric.clone());
                let store = Store::new(fabric.clone(), 0);
                (Host { index, fabric: fabric.clone(), cores, store }, Arc::default())
            })
            .collect();
        let start = |index: usize, life: u64| {
            let (host, probe) = hosts[index].clone();
            let setup = Setup {
                member: Ed25519Lists::committee(4, 0).remove(index),
                elector: Ed25519Lists::elector(),
                relay: None,
                open: Arc::default(),
                payload: 1000,
                timers: Timers::default(),
                keep: 10_000,
                probe,
                only: None,
                observer: None,
            };
            let context =
                context.child("validator").with_attribute("index", index).with_attribute("life", life);
            let context = Context::new(Runtime::Simulated(context), host);
            context.spawn(move |context| node::run(context, setup, 3, async {}))
        };
        let height = |index: usize| hosts[index].1.blocks.lock().last().map_or(0, |block| block.height);
        let seconds = |count| context.sleep(Duration::from_secs(count));
        let tasks: Vec<_> = (0..4).map(|index| start(index, 0)).collect();
        seconds(10).await;
        assert!(height(0) > 20);

        fabric.partition(&[0, 1], &[2, 3], true);
        seconds(1).await;
        let held = height(0);
        seconds(5).await;
        assert_eq!(height(0), held);
        fabric.partition(&[0, 1], &[2, 3], false);
        seconds(5).await;
        assert!(height(0) > held + 10);

        tasks[3].abort();
        seconds(10).await;
        let (left, reached) = (height(3), height(0));
        assert!(reached > left + 10);
        let _again = start(3, 1);
        seconds(20).await;
        assert!(height(3) > reached);
    });
}
