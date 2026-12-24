//! Benchmark rows: key generation, signing and resharing with no fault, and signing beside f faulty parties.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::circuit::Form;
use gyre::message::{DEAL, PARTS, SHARES};
use gyre::task::Kind;
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use net::{Cheat, Net, pool};

/// The cells with f = min((T - 1)/2, N - T), so that f faulty parties are borne.
const CELLS: [(usize, usize); 5] = [(3, 4), (3, 5), (7, 10), (17, 25), (67, 100)];

/// Answers the hello and deals, and then says nothing.
const SILENT: Cheat = |_, _, answer| (answer[0] == DEAL).then_some(answer);
/// Sends false shares in every opening of responses.
const FALSE_SHARES: Cheat = |_, _, mut answer| {
    if answer[0] == SHARES && answer.len() > 8000 {
        answer[1] ^= 1;
    }
    Some(answer)
};
/// Sends one false part in a large round of products.
const FALSE_PART: Cheat = |_, _, mut answer| {
    if answer[0] == PARTS && answer.len() > 50_000 {
        answer[1] ^= 1;
    }
    Some(answer)
};

/// One run from a fresh key. Cheaters start after key generation: f at once, or the staged ones batch by batch.
/// A run with no fault ends in a resharing.
fn run(
    t: usize,
    n: usize,
    batch: usize,
    at_once: usize,
    count: u64,
    cheat: Option<Cheat>,
    staged: usize,
    form: Form,
    seeds: Seeds,
) -> (Meter, Net) {
    let f = ((t - 1) / 2).min(n - t);
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, seeds));
    let mut group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
    (group.form, net.renews) = (form, true);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), batch, at_once);
    net.staged = (0..staged).map(|i| (i, cheat.unwrap())).collect();
    for i in 0..f {
        net.parties[i].cheat = if staged > 0 { None } else { cheat };
    }
    net.sign_many(&mut meter, &mut group, &task, count).unwrap();
    // The rows on an attempt need a batch that lists no cheater.
    if net.prepared == net.fault.1 {
        net.sign_many(&mut meter, &mut group, &task, 1).unwrap();
    }
    assert_eq!(net.failed, staged as u64);
    if cheat.is_none() {
        let mut next = net.group(&(0..n).collect::<Vec<_>>(), t, f);
        net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    }
    (meter, net)
}

/// The bytes and the time of the busiest party, and the time of the coordinator.
fn costs(sent: impl Iterator<Item = u64>, cpu: impl Iterator<Item = f64>, coordinator: f64) -> [f64; 3] {
    [sent.max().unwrap() as f64, cpu.fold(0.0, f64::max), coordinator]
}

/// Prints these three costs, each run with the count that divides them.
fn three(design: &str, setting: &Setting, of: &str, runs: &[([f64; 3], u64)]) {
    let column = |k: usize| -> Vec<_> { runs.iter().map(|r| (r.0[k], r.1)).collect() };
    Row::mean(design, setting, &format!("bytes-{of}"), "B", &column(0)).print();
    Row::median(design, setting, &format!("cpu-party-{of}"), &column(1)).print();
    Row::median(design, setting, &format!("cpu-coordinator-{of}"), &column(2)).print();
}

/// The common rows, and the costs of one prepared attempt, which do not depend on the luck of acceptance. These and
/// the rounds of a batch come from the batches that list no cheater, and the other batches have rows of their own.
fn report(design: &str, setting: &Setting, pool: usize, plain: bool, runs: Vec<(Meter, Net)>) {
    let attempt = |(meter, net): &(Meter, Net)| {
        let (all, fault) = (meter.of(Phase::Offline), &net.fault.0);
        let sent = all.sent.iter().zip(&fault.sent).map(|(all, fault)| all - fault);
        let cpu = all.cpu.iter().zip(&fault.cpu).map(|(all, fault)| all - fault);
        (costs(sent, cpu, all.coordinator_cpu - fault.coordinator_cpu), net.prepared - net.fault.1)
    };
    three(design, setting, "attempt", &runs.iter().map(attempt).collect::<Vec<_>>());
    let each = |of: fn(&Net) -> f64| -> Vec<_> { runs.iter().map(|r| (of(&r.1), 1)).collect() };
    if plain {
        Row::mean(design, setting, "store-proof", "B", &each(|net| net.proof as f64)).print();
    } else {
        let fault = |t: &Tally| (costs(t.sent.iter().copied(), t.cpu.iter().copied(), t.coordinator_cpu), 1);
        three(design, setting, "fault", &runs.iter().map(|r| fault(&r.1.fault.0)).collect::<Vec<_>>());
        Row::mean(design, setting, "attempts-fault", "count", &each(|net| net.fault.1 as f64)).print();
        Row::mean(design, setting, "rounds-fault", "count", &each(|net| net.fault.0.rounds as f64)).print();
        let rounds = |(meter, net): &(Meter, Net)| {
            let (all, fault) = (meter.of(Phase::Offline), &net.fault.0);
            ((all.rounds - fault.rounds) as f64, all.begun - fault.begun)
        };
        let rounds: Vec<_> = runs.iter().map(rounds).collect();
        Row::mean(design, setting, "rounds-offline", "count", &rounds).print();
    }
    Row::exact(design, setting, "store-pool", pool, "B").print();
    let meters: Vec<_> = runs.into_iter().map(|r| r.0).collect();
    // Cheaters start after key generation, so its rows are printed for the runs with no fault alone.
    for row in bench::rows(design, setting, &meters) {
        if plain || !(row.what.ends_with("keygen") || row.what == "rounds-offline") {
            row.print();
        }
    }
}

fn main() {
    let quick = bench::quick();
    for (t, n) in bench::cells(&CELLS) {
        let f = ((t - 1) / 2).min(n - t);
        let (batch, repeats, count) = if quick {
            (8, 1, 1)
        } else if n > 50 {
            (16, 2, 5)
        } else {
            (32, 3, 20)
        };
        let base = || Setting::new(t, n, f).with("batch", batch);
        let plays: [(&str, usize, Option<Cheat>, usize); 5] = [
            ("none", 1, None, 0),
            ("none", 4, None, 0),
            ("f silent", 1, Some(SILENT), 0),
            ("f send false shares", 1, Some(FALSE_SHARES), 0),
            // A replay of 100 parties takes minutes, so one spoiled batch stands for f there.
            if n > 50 {
                ("one spoils a batch", 1, Some(FALSE_PART), 1)
            } else {
                ("f spoil a batch each", 1, Some(FALSE_PART), f)
            },
        ];
        // A quick run takes the first play and the first with faults.
        let (step, chosen) = if quick { (2, 2) } else { (1, 5) };
        for (name, at_once, cheat, staged) in plays.into_iter().step_by(step).take(chosen) {
            let setting = if name == "none" {
                base()
            } else {
                base().with_text("faults", name).with("signatures", count as usize)
            };
            let setting = setting.with("at once", at_once);
            let repeats = if name == "none" && at_once == 1 { repeats } else { 1 };
            let run = |r| run(t, n, batch, at_once, count, cheat, staged, Form::Short, Seeds::Run(r));
            let pool = pool(Form::Short, batch);
            report("gyre", &setting, pool, name == "none", (0..repeats).map(run).collect());
        }
        for at_once in if quick { 1..2 } else { 1..3 } {
            let at_once = at_once * at_once;
            let run = |r| run(t, n, batch, at_once, count, None, 0, Form::Wide, Seeds::Run(r));
            let runs = if at_once == 1 { repeats } else { 1 };
            let (setting, pool) = (base().with("at once", at_once), pool(Form::Wide, batch));
            report("gyre-band", &setting, pool, true, (0..runs).map(run).collect());
        }
        Row::exact("gyre", &base(), "verify-bytes", gyre::finish::SIG_BYTES, "B").print();
    }
}
