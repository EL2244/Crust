//! Five scenes of tests/scenes.rs on the seeds 1 to 20, in simulated time, each beside its controls. The tests play
//! seed 1. Counts start after the first second, unless a line says otherwise.
//! Run: cargo run --release -p chain-relay --example seeds

#[path = "../tests/scene/mod.rs"]
mod scene;

use chain_relay::{Settings, wire::Kind};
use scene::{Corrupt, Form, Lies, Outcome, Scene, Toy, Votes, ms, play};
use std::{thread, time::Duration};

const SEEDS: u64 = 20;

type Figure<'a> = (&'a str, &'a dyn Fn(&Outcome) -> f64);

/// Plays the scene on all seeds, and prints a line for each figure.
fn show(name: &str, scene: &Scene, figures: &[Figure]) {
    let mut runs: Vec<_> = thread::scope(|scope| {
        let some = |first| {
            let seeds = (1..=SEEDS).filter(move |seed| seed % 4 == first);
            move || {
                seeds.map(|seed| (seed, play::<Toy>(&Scene { seed, ..scene.clone() }))).collect::<Vec<_>>()
            }
        };
        let jobs: Vec<_> = (0..4).map(|first| scope.spawn(some(first))).collect();
        jobs.into_iter().flat_map(|job| job.join().unwrap()).collect()
    });
    runs.sort_by_key(|run| run.0);
    assert!(runs.iter().all(|run| !run.1.framed(scene.n)));
    for (what, figure) in figures {
        let mut all: Vec<f64> = runs.iter().map(|run| figure(&run.1)).collect();
        let first = all[0];
        all.sort_by(f64::total_cmp);
        let (least, median, most) = (all[0], (all[9] + all[10]) / 2.0, all[19]);
        println!("  {:78} {first:6.0} {least:6.0} {median:8.1} {most:6.0}", format!("{name}: {what}"));
    }
}

/// How long the oldest certificate of validator 0 that some honest validator lacks at the end has waited, in ms.
fn lacking(run: &Outcome) -> f64 {
    let all = &run.held[..run.validators];
    let open =
        all[0].iter().filter(|(slot, _)| all.iter().any(|held| !held.keys().any(|other| other.covers(slot))));
    open.map(|(_, at)| (run.last - *at).as_millis() as f64).fold(0.0, f64::max)
}

fn main() {
    let relay = Form::Relay(Settings::default());
    let acting =
        |form, votes| Scene { corrupt: Corrupt::Acting(votes, Lies::default()), ..Scene::new(10, form) };
    let lost: Figure = ("views lost", &|run| run.nullified() as f64);
    let blocks: Figure = ("blocks", &|run| run.blocks() as f64);
    println!("  {:78} {:>6} {:>6} {:>8} {:>6}", "", "seed 1", "least", "median", "most");

    println!("A lone holder among 10 validators, for 5 s");
    let last =
        |run: &Outcome| run.held[run.validators - 1].keys().filter(|slot| slot.kind == Kind::Nullify).count();
    let from_start: Figure = ("views lost with the first second", &|run| last(run) as f64);
    for (name, form, leader, certification) in [
        ("relay, timers of 270 and 340 ms", relay, 270, 340),
        ("relay, timers of 150 and 220 ms", relay, 150, 220),
        ("plain, timers of 150 and 220 ms", Form::Plain, 150, 220),
    ] {
        let (leader_timeout, certification_timeout) = (ms(leader), ms(certification));
        let scene = Scene { leader_timeout, certification_timeout, ..acting(form, Votes::OneHolder) };
        show(name, &scene, &[lost, from_start, blocks]);
    }

    println!("The same with long timers, from the start to 6,000 ms");
    let hour = Duration::from_secs(3600);
    let mute = Form::Relay(Settings { grace: hour, timeout: hour, ..Settings::default() });
    let longest: Figure = ("ms from first holder to last, at most", &|run| *run.spreads().last().unwrap());
    let open: Figure = ("ms that the oldest certificate lacking at the end has waited", &lacking);
    show("relay", &Scene { warm: ms(0), ..acting(relay, Votes::OneHolder) }, &[longest, open, blocks]);
    show("no asks", &Scene { warm: ms(0), ..acting(mute, Votes::OneHolder) }, &[open, blocks]);

    println!("The same under a quota of messages a second, for 10 s");
    for quota in [20, 5] {
        for (name, form) in [("relay", relay), ("plain", Form::Plain)] {
            let scene = Scene { quota, end: ms(11_000), ..acting(form, Votes::OneHolder) };
            show(&format!("{name}, quota {quota}"), &scene, &[blocks]);
        }
    }

    println!("Four of 13 validators lie 120 ms away and are denied votes, for 8 s");
    for (name, replay) in [("relay", true), ("relay with no replay", false)] {
        let scene = Scene {
            n: 13,
            delay: |a, b| if (1..=4).contains(&a) || (1..=4).contains(&b) { 120 } else { 10 },
            jitter: 1,
            end: ms(9000),
            ..acting(Form::Relay(Settings { replay, ..Settings::default() }), Votes::StarveAndRest(4))
        };
        show(name, &scene, &[lost]);
    }

    println!(
        "One of 10 validators has a downlink of 20 Mbit/s (thin), or is cut off from 2 to 4 s, in runs to 7 s"
    );
    let level: Figure = ("ms after the cut until it is within a view of the others", &|run| {
        run.caught_up(0, ms(4000)).map_or(f64::INFINITY, |at| at.as_millis() as f64)
    });
    let behind: Figure = ("views behind at the end", &|run| {
        run.finalized(9, run.end).saturating_sub(run.finalized(0, run.end)) as f64
    });
    let median: Figure =
        ("median ms from first holder to last", &|run| run.spreads()[run.spreads().len() / 2]);
    let slow: Figure = ("% of certificates that take over 200 ms", &|run| {
        100.0 * run.spreads().iter().filter(|spread| **spread > 200.0).count() as f64
            / run.spreads().len() as f64
    });
    for (case, thin, cut) in [("thin and cut", true, true), ("thin", true, false), ("cut", false, true)] {
        for (name, form) in [("relay", relay), ("plain", Form::Plain)] {
            let mut scene = Scene { end: ms(7000), ..Scene::new(10, form) };
            scene.downlink = if thin {
                |peer| if peer == 0 { 20_000_000 } else { 1_000_000_000 }
            } else {
                |_| 1_000_000_000
            };
            scene.cut = cut.then_some((1, ms(2000), ms(4000)));
            let figures = [level, behind, median, slow, blocks];
            show(&format!("{name}, {case}"), &scene, &figures[usize::from(!cut)..]);
        }
    }
}
