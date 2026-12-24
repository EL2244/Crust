//! Robust Frazil on dealt keys among 3F + 1 holders, of which OUT do not prepare. Arguments: a word, F, OUT, the
//! attempts of the batch and the width of the benchmark's schedule (3), which sets the count of kits. A last word short
//! takes short circuits.
//! batch: a first batch.
//! run: the accounts on the run for u after one flipped bit.
//! forged: a case on the run for u of a batch that never ran, under the signatures of cheaters, at up to five holders.
//! questions: questions on the two sides of each test of a dead batch, each over the whole sum, at one preparer.
extern crate party_heap as harness;
#[path = "../../../frazil-robust/tests/common/mod.rs"]
mod common;

use common::{World, last, once};
use frazil_robust::ahead::Stage;
use frazil_robust::batch::{self, DESCRIBED, Opening};
use frazil_robust::coordinator::Schedule;
use frazil_robust::items::Source;
use frazil_robust::letter::{ANSWER, QUESTION, STEP, join};
use frazil_robust::{Abort, Party, case, holder};
use harness::heap::{self, Owner};
use harness::meter::thread_time;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, hand, number, spread};
use seed_engine::firm::claims::Tag;
use seed_engine::firm::tally::Birth;
use seed_engine::hash::digest;

fn meter(n: usize) -> Meter {
    Meter::new(n).with_long_steps()
}

fn whole(mut w: World, out: usize) {
    w.batch(&mut meter(w.p.n).from_begin());
    assert_eq!(w.coordinator.counts().events, 0);
    println!("  fullest preparer: {}", heap::fullest(0..w.p.n - out));
    println!("  coordinator: {}", heap::of(Owner::Coordinator));
}

fn run(mut w: World) {
    w.lie = Some(Box::new(|j, p, b, x| {
        let first = |s: &Stage| matches!(s, Stage::Run(r, _) if r.done() == 0);
        if j == 1 && last(b).0 == STEP && p.ahead().is_some_and(|a| first(&a.stage)) {
            x.as_mut().unwrap()[9] ^= 1;
        }
    }));
    w.apart = Some(meter(w.p.n).from_begin());
    w.batch(&mut meter(w.p.n));
    let (apart, honest) = (w.apart.as_ref().unwrap().of(Phase::Online), (0..w.p.n).filter(|j| *j != 1));
    assert!(apart.rounds == 2 && w.coordinator.active() ^ w.p.all() == 2);
    println!("  fullest honest holder: {}", heap::fullest(honest.clone()));
    println!("  coordinator: {}", heap::of(Owner::Coordinator));
    let times = Vec::from_iter(honest.map(|j| apart.cpu[j]));
    println!("  time: honest holders {}, coordinator {:.2} s", spread(&times), apart.coordinator_cpu);
}

/// Bytes of an element of the check ring of values modulo 2^17.
const ELEMENT: usize = 544;

/// The case on so many attempts, with so many opened elements in its record, what goes beside it and the name of its rows.
fn made_up(w: &mut World, size: usize, opened: usize) -> (Vec<u8>, Vec<u8>, [u8; 64]) {
    let (group, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    let (order, preparers) = w.coordinator.order(size, w.short).unwrap();
    let (kid, setup, body) = (group.kid, group.setup, order.encode());
    let source =
        Source::new(&group, Birth { kid, setup, preparers, body, held: [7; 64], salts: [9; 64] }).unwrap();
    let (done, told) = (Opening::new(&terms, &source).unwrap().1.last_tally().0, vec![0; DESCRIBED * size]);
    let counts = [done + 1, ELEMENT * opened].map(|x| (x as u16).to_le_bytes()).concat();
    let name = batch::name(&group, &source, &[3; 64]);
    let record = [&counts, &name[..], &vec![5; 64 * done], &vec![0; ELEMENT * opened]].concat();
    let beside = digest("frazil-robust/beside", &[&told]);
    let case = [&[5][..], &source.birth.encode(), &[3; 64], &beside, &record].concat();
    (case, told, digest("seed-engine/firm-rows", &[&[1, 1, 0, 0, 0, 0], &source.rid, &record]))
}

fn forged(mut w: World) {
    // Holder 1 stands for anyone who finds the form of the record and the count of levels, which are public.
    let reads = |&opened: &usize| {
        let (case, told, _) = made_up(&mut w, 12, opened);
        let h = w.parties[1].inside().0;
        case::held((&h.share, &h.keys), (&case, &told), &[0], None)
            .and_then(|mut x| x.last(0, &h.keys))
            .is_ok()
    };
    let (opened, size) = ((0..20).find(reads).expect("a record that is read"), w.size);
    let ((case, told, rows), group, seeds) =
        (made_up(&mut w, size, opened), w.parties[0].group().clone(), w.seeds);
    // A tail names its prover, its levels, the ring and the rows. Any digests and values follow.
    let tail = |j: usize, levels: usize| {
        let head = [j as u8, levels as u8, 8];
        let mut tail = [&head[..], &rows, &vec![1; 64 * (levels + 3)], &[0; 2 * ELEMENT]].concat();
        let on = [&group.kid[..], &(case.len() as u32).to_le_bytes(), &case, &tail];
        let mut signer = holder::signer(&group, j, &seeds.get("claims", j, 0), &[9; 64]).unwrap().0;
        let signature = signer.sign(&group.kid, Tag::Summary, &digest("seed-engine/firm-summary", &on), &[]);
        tail.extend(signature);
        tail
    };
    let letter = |count: usize, levels| {
        let parts = [case.clone(), told.clone()].into_iter().chain((0..count).map(|j| tail(j, levels)));
        [&[ANSWER, count as u8][..], &join(&Vec::from_iter(parts))].concat()
    };
    let (f, take) = (w.p.f, |p: &mut Party, b: &[u8]| p.take(None, b));
    let honest = Vec::from_iter((f..w.p.n).rev().take(5));
    let ends = hand("one tail of a false form, refused", (&honest, &mut w.parties), &letter(1, 0), take);
    assert!(ends.iter().all(|end| *end == Err(Silence::Aborted(Abort::Malformed))));
    let levels =
        (1..9).rev().find(|&levels| w.parties[1].take(None, &letter(1, levels)).is_ok()).expect("a form");
    let ends =
        hand("F tails of the true form, answered", (&honest, &mut w.parties), &letter(f, levels), take);
    assert!(ends.iter().all(Result::is_ok));
}

/// Kind 2 asks for a cut of a range of a sum. Sum 0 is the left side in slot 0, and sum 1 the right side.
fn cut(test: u8, side: u32, from: u32, to: u32) -> Vec<u8> {
    [&[QUESTION, 2, test][..], &[side, 0, 0, from, to].map(u32::to_le_bytes).concat()].concat()
}

/// The length of a sum, which is public, from the refusals of a cheater that keeps no count of questions.
fn length(p: &mut Party, test: u8, side: u32) -> u32 {
    (0..26).rev().fold(0, |known, bit| {
        let Some(Stage::Dead(run, _)) = p.ahead().map(|a| &mut a.stage) else { panic!("a dead batch") };
        run.ask_again();
        let to = known + (1 << bit);
        if p.take(None, &cut(test, side, to - 1, to)).is_ok() { to } else { known }
    })
}

fn ask(p: &mut Party, question: &[u8]) -> f64 {
    let (end, time) = thread_time(|| heap::call(Owner::Party(2), question.len(), || p.take(None, question)));
    heap::rest(Owner::Party(2));
    end.map(|_| time).expect("an answer")
}

fn questions(mut w: World) {
    let (mut lie, mut all) = (once(1, STEP, 20, 9), Vec::new());
    w.lie = Some(Box::new(move |j, p, b, x| {
        lie(j, p, b, x);
        if j == 1 && last(b).0 == QUESTION {
            all = Vec::from_iter((0..6).map(|test| [0, 1].map(|side| (length(p, test, side), side))));
        } else if j == 2 && last(b).0 == QUESTION {
            for (test, sides) in (0..).zip(&all).filter(|x| x.1[0].0 > 0) {
                let both = sides.map(|(lanes, side)| cut(test, side, 0, lanes));
                println!("  test {test}, sums of {} and {} lanes", sides[0].0, sides[1].0);
                heap::start();
                let first = ask(p, &both[0]);
                println!("  first question: {}", heap::of(Owner::Party(2)));
                heap::start();
                let more = [(); 5].map(|_| [ask(p, &both[1]), ask(p, &both[0])]);
                let [right, left] = [0, 1].map(|side| spread(&more.map(|x| x[side])));
                println!("  five turns on both sides: {}", heap::of(Owner::Party(2)));
                println!("  time: first {first:.2} s, left {left}, right {right}");
            }
            // A coordinator that asks so has no use for the search.
            std::process::exit(0);
        }
    }));
    w.batch(&mut meter(w.p.n));
    panic!("no question came");
}

fn main() {
    let (what, f, out) = (std::env::args().nth(1).unwrap_or_default(), number(2, 1), number(3, 0));
    let (mut w, width) = (World::dealt(f, Seeds::Run(1), false), number(5, 3));
    (w.size, w.short) = (number(4, 36), std::env::args().any(|word| word == "short"));
    w.choose(|c| c.preparers >>= out);
    w.coordinator.reschedule(Schedule { width, ahead: width, length: 3 * width, least: 3 * width }).unwrap();
    let (kits, form) =
        (w.coordinator.order(w.size, w.short).unwrap().0.kits, ["deep", "short"][w.short as usize]);
    println!("{what} among {} less {out}: {} attempts, {kits} kits, {form} circuits", w.p.n, w.size);
    match &what[..] {
        "batch" => whole(w, out),
        "run" => run(w),
        "forged" => forged(w),
        "questions" => questions(w),
        _ => panic!("batch, run, forged or questions"),
    }
}
