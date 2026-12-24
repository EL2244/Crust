//! The 15 circuits (LedgerRules/RegistryIdsLemmas.lean) and their parts.
use crate::witness::*;
use crate::Setting;
use circuits::program::{parse, words, Part};
use circuits::{advice, compile::*, fill::Plan, host::System};
use key_proof::text::{Check, Lanes, Text};
use prover::node::{sixteen, trace_words, Constants, Frames, Spec};
use prover::{cx::Part as Region, hash::bytes_of};

/// In the order of the registry key. Shapes and layouts are those of the baseline.
pub fn fifteen() -> Vec<Spec> {
    let (base, pool) = (sixteen(), vec![5, 6, 7, 12, 11, 10, 19]);
    let line = |id: u64| {
        let mut s = base.iter().find(|s| s.id == if id == 12 { 5 } else { id }).unwrap().clone();
        match id {
            12 => (s.id, s.name) = (12, "re"),
            6 | 7 | 11 | 16 => s.slots.fill(pool.clone()),
            65 => s.slots = vec![vec![7]],
            _ => {}
        }
        s
    };
    [12, 5, 6, 7, 65, 11, 1, 2, 10, 3, 4, 16, 17, 18, 19].map(line).into()
}

pub fn frames(s: &Setting) -> Frames {
    Frames { specs: fifteen(), consts: Constants::new(&s.net.cv(ledger::net::tag::TRAP)) }
}

/// Provers and verifiers for the circuits in dir.
pub fn system(s: &Setting, dir: &str) -> System {
    System::load(&s.net, dir, frames(s))
}

pub fn chk(s: &Setting, id: usize) -> Text {
    Text::new(&s.fmt, if id == MERGER { MERGER_SLOTS } else { LINK_SLOTS }, Lanes(true, true))
}

/// A test that a step can fail.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Rule {
    /// a child is invalid or of a circuit that the slot does not take
    Child,
    /// a rule of the link, by its number in Lean
    Link(u64),
    Chk(Check),
    /// the relation of another circuit
    Other,
    /// two parts disagree on a port, or a part disagrees with the frame
    Port,
}

fn read(dir: &str, name: &str) -> Vec<u64> {
    words(&std::fs::read(format!("{dir}/{name}")).expect("a file of the circuits"))
}

pub fn parts(dir: &str, id: usize) -> Vec<Part> {
    parse(&read(dir, &format!("p.{id}")))
}

/// The number of the rule behind each term of the link's relation that must vanish.
pub fn rules(dir: &str) -> Vec<u64> {
    read(dir, "n.11")
}

/// Lays out circuit id from the parts in src, without the rules in off, and writes its files to dir. Returns its sizes.
pub fn lay(s: &Setting, src: &str, dir: &str, id: usize, off: &[Rule]) -> String {
    let put = |x: &str, w: &[u64]| std::fs::write(format!("{dir}/{x}.{id}"), bytes_of(w)).unwrap();
    let mut w = read(src, &format!("p.{id}"));
    if id == MERGER || id == LINK_ID {
        // the prover fills the part sig0 from the witness's first list of plain variables
        w[0] += 1;
        w.extend([4, b's' as u64, b'i' as u64, b'g' as u64, b'0' as u64, 0, 0]);
        w.extend(chk(s, id).image(1100, |c| !off.contains(&Rule::Chk(c))));
        w.extend([0, 0]);
    }
    let mut parts = parse(&w);
    if id == LINK_ID {
        let mut rule = rules(src).into_iter();
        parts[0].zeros.retain(|_| !off.contains(&Rule::Link(rule.next().unwrap())));
    }
    let frames = frames(s);
    let (mut cx, ports) = frames.setup(id as u64);
    // the merger is short of words, and takes those of blocks that make no call
    let spare = if id == MERGER { 400 } else { 0 };
    (0..spare).for_each(|_| cx.release_block(Region::Main));
    let zone = cx.one() & !255;
    let frame: Vec<u32> = ports.columns().iter().map(|c| c - zone).collect();
    let mut t = Target::new(&mut cx);
    let c = compile(&mut t, &parts, &frame);
    let copies = t.copies();
    let left = (cx.left(Region::Main), cx.left(Region::Copies));
    put("p", &w);
    put("f", &[&[frame.len() as u64][..], &frame.iter().map(|&c| c as u64).collect::<Vec<_>>()].concat());
    put("a", &advice::write(&parts, &c, copies));
    put("t", &trace_words(&cx, &ports));
    put("w", &Plan::new(&c, copies).to_words());
    let room = frames.spec(id as u64).shape.cap() - frames.spec(id as u64).shape.zb() - 1;
    let calls = room - spare - left.0[0] - if copies.1 > 1 { copies.1 as usize * left.1[0] } else { 0 };
    let report = format!("{id}: {calls} hash calls of {room}; rows for products, linear forms and sums {:?}", cx.rows());
    cx.finish(id as u64).1.unwrap().save(&format!("{dir}/c.{id}")).unwrap();
    report
}
