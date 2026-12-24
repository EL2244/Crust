//! Rows on a first signature beside cheaters at random places, at 17 of 25 with batches of four attempts.
//! Each changes one bit at one step, drawn at random, of every batch or online phase, if it sends there.
//! Packed rows take plain batches where widen packs nothing. form=plain, form=packed, cheaters=J pick cells.
use crate::run;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench, stock};
use moulin_majority::committee::{Shared, Task};
use moulin_majority::select::Selector;

/// One run up to the first signature: the bytes of the busiest honest party, and the failed sets.
fn first(world: &mut run::World, on: &Shared, packs: bool, cheaters: usize, repeat: u64) -> (f64, f64) {
    let (t, n) = (on.committee.t(), on.committee.n());
    let draw = |purpose: &str, i: usize| {
        u64::from_le_bytes(Seeds::Run(repeat).get(purpose, 100 * cheaters + i, packs as u64))
    };
    let mut order = Vec::from_iter(0..n);
    order.sort_by_key(|&i| draw("seat", i));
    let rounds = if packs { 20 } else { 19 };
    let plans = Vec::from_iter(
        order[..cheaters]
            .iter()
            .map(|&i| (i, draw("step", i) as usize % (rounds + 6), draw("bit", i) as usize)),
    );
    let mut meter = Meter::new(n);
    let lies = plans.clone();
    meter.tamper(move |hop, mut message| {
        let step = hop.step + if hop.phase == Phase::Online { rounds } else { 0 };
        for lie in lies.iter().filter(|lie| hop.from_party && (lie.0, lie.1) == (hop.party, step)) {
            let bits = 8 * message.len().max(1);
            message.get_mut(lie.2 % bits / 8).into_iter().for_each(|byte| *byte ^= 1 << (lie.2 % 8));
        }
        Some(message)
    });
    let (mut selector, mut failed, everyone) = (Selector::new(n, t, 4), 0, Vec::from_iter(1..=n as u8));
    'signed: loop {
        let pick = selector.pick(&everyone).expect("a set is left");
        let (set, k, w) = if packs { selector.widen(&pick) } else { (pick.parties.clone(), 0, 0) };
        let task = Task::batch(on, &set, 4, k, w).unwrap();
        let found = world.prepare(&mut meter, on, 0, task.clone()).and_then(|mut batch| {
            for number in batch.left() {
                let signatures =
                    world.sign(&mut meter, &mut batch, 0, &task, &[number], &run::framed(b"", b"m"))?;
                if let Some(signature) = signatures.first() {
                    stock::assert_verifies(on.key.bytes(), b"", b"m", signature);
                    return Ok(true);
                }
            }
            Ok(false)
        });
        match found {
            Ok(true) => break 'signed,
            Ok(false) => {}
            Err(found) => {
                selector.note(&found);
                failed += 1;
            }
        }
    }
    let cheats = |index: u8| plans.iter().any(|plan| plan.0 + 1 == index as usize);
    assert!(selector.named().iter().all(|&i| cheats(i)), "an honest party was named");
    assert!(
        selector.pairs().iter().all(|&(i, j)| cheats(i) || cheats(j)),
        "two honest parties are in dispute"
    );
    let sent = |i: usize| meter.of(Phase::Offline).sent[i] + meter.of(Phase::Online).sent[i];
    ((0..n).filter(|&i| !cheats(i as u8 + 1)).map(sent).max().unwrap() as f64, failed as f64)
}

/// Prints the rows.
pub fn rows() {
    let (t, n, repeats) = if bench::quick() { (3, 5, 1) } else { (17, 25, 10) };
    let arguments = Vec::from_iter(std::env::args().skip(1));
    let counts =
        Vec::from_iter(arguments.iter().filter_map(|a| a.strip_prefix("cheaters=")?.parse::<usize>().ok()));
    let mut world = run::World::new(n, Seeds::Run(0));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    for (design, other, packs) in
        [("moulin-majority", "form=packed", false), ("moulin-packed", "form=plain", true)]
    {
        for j in 0..(t - 1) / 2 + 1 {
            if arguments.iter().any(|a| a == other) || !(counts.is_empty() || counts.contains(&j)) {
                continue;
            }
            let runs =
                Vec::from_iter((0..repeats).map(|repeat| first(&mut world, &shared, packs, j, repeat)));
            let setting =
                Setting::new(t, n, (t - 1) / 2).with("batch", 4).with("cheaters", j).with("sealed", 1);
            let rows = |of: fn(&(f64, f64)) -> f64| Vec::from_iter(runs.iter().map(|run| (of(run), 1)));
            Row::mean(design, &setting, "bytes-first", "B", &rows(|run| run.0)).print();
            Row::mean(design, &setting, "failed-sets", "count", &rows(|run| run.1)).print();
        }
    }
}
