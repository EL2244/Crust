//! The lines of a whole run from fixed seeds, and the comparison of lines with a file of vectors/.
#![allow(dead_code)]
use std::cell::RefCell;
use std::rc::Rc;

use harness::seed::Seeds;
use harness::stock::assert_verifies;
use harness::{Hop, Meter, Phase};
use moulin_unaided::Crs;
use moulin_unaided::engine::Engine;
use sha3::{Digest, Sha3_256};

use crate::common::{
    Group, Ready, STANDARD, batch, keygen, last_signers, lucky, reshare, sign, sign_key_file,
};

fn line(name: &str, bytes: &[u8]) -> String {
    format!("{name}: {} {}\n", bytes.len(), harness::hex(&Sha3_256::digest(bytes)))
}

fn shares(name: &str, group: &Group) -> String {
    let each =
        group.shares.iter().map(|share| line(&format!("{name} share {}", share.index()), &share.write()));
    line(&format!("{name} public part"), &group.key.write()) + &each.collect::<String>()
}

/// Each message that the meter carried, with its place.
type Seen = RefCell<Vec<(Hop, Vec<u8>)>>;

/// One line for what the coordinator opened a session with, and two for each round.
fn rounds(name: &str, seen: &Seen) -> String {
    let (seen, mut out) = (seen.take(), String::new());
    for part in seen.chunk_by(|a, b| (a.0.step, a.0.from_party) == (b.0.step, b.0.from_party)) {
        let (hop, round) = (part[0].0, part[0].0.step + (part[0].0.phase == Phase::Online) as usize);
        let joined = Vec::from_iter(part.iter().flat_map(|(_, bytes)| bytes.iter().copied()));
        out += &match (hop.from_party, hop.step) {
            (true, _) => line(&format!("{name} round {round} messages"), &joined),
            (false, 0) => line(&format!("{name} opens"), &part[0].1),
            (false, _) => line(&format!("{name} round {} replies", round - 1), &joined),
        };
    }
    out
}

/// A run from fixed seeds, with the lines formed so far.
struct Run {
    name: &'static str,
    each_round: bool,
    crs: Crs,
    meter: Meter,
    seen: Rc<Seen>,
    out: String,
}

impl Run {
    fn new(name: &'static str, each_round: bool) -> Self {
        let (mut meter, seen) = (Meter::new(8), Rc::new(RefCell::new(Vec::new())));
        let log = seen.clone();
        meter.tamper(move |hop, message| {
            log.borrow_mut().push((hop, message.clone()));
            Some(message)
        });
        Self { name, each_round, crs: Crs::new(), meter, seen, out: String::new() }
    }

    fn ended(&mut self, session: &str, passed: bool) {
        let lines = rounds(&format!("{} {session}", self.name), &self.seen);
        self.out += if self.each_round { &lines } else { "" };
        self.out += &format!("{} {session}: {}\n", self.name, if passed { "passes" } else { "fails" });
    }

    /// A key generation, and a resharing from these signers to a new committee of the same size.
    fn moved_key<E: Engine + Send>(&mut self, size: (usize, usize), set: u8, signers: &[u8]) -> Group {
        let seeds = Seeds::Fixed(self.name);
        let group = lucky(|n| {
            let group = keygen::<E>(&mut self.meter, &mut self.crs, size, set, seeds, n);
            self.ended(&format!("key generation {n}"), group.is_ok());
            group
        });
        let group = group.unwrap();
        self.out += &shares(&format!("{} key generation", self.name), &group);
        let moved = lucky(|n| {
            let moved = reshare::<E>(&mut self.meter, &mut self.crs, &group, signers, size, seeds, n);
            self.ended(&format!("resharing {n}"), moved.is_ok());
            moved
        });
        let moved = moved.unwrap();
        self.out += &shares(&format!("{} resharing", self.name), &moved);
        moved
    }

    fn batch<E: Engine + Send>(&mut self, group: &Group, signers: &[u8], number: u64) -> Option<Ready> {
        let ready =
            batch::<E>(&mut self.meter, &mut self.crs, group, signers, 4, Seeds::Fixed(self.name), number);
        self.ended(&format!("batch {number}"), ready.is_ok());
        ready.ok()
    }
}

/// A key generation at 2 of 3, a resharing to a new 2 of 3, and batches of 4 until a message is signed.
pub fn run<E: Engine + Send>(name: &'static str, set: u8, each_round: bool) -> String {
    let mut run = Run::new(name, each_round);
    let group = run.moved_key::<E>((2, 3), set, &[1, 3]);
    for number in 0..8 {
        let Some(mut ready) = run.batch::<E>(&group, &last_signers(&group), number) else { continue };
        for attempt in ready.coordinator.left() {
            let signed = sign(&mut run.meter, &mut ready, &[attempt], &[0; 8]).unwrap();
            run.ended(&format!("batch {number} attempt {attempt}"), !signed.is_empty());
            if let Some(signature) = signed.first() {
                assert_verifies(group.key.public_key(), b"", &[0; 8], signature);
                return run.out + &line(&format!("{name} signature"), signature);
            }
        }
    }
    panic!("no attempt signs");
}

/// A run at 3 of 4 in which all four parties compute. One batch serves a request of two attempts and the key file.
pub fn varied<E: Engine + Send>(name: &'static str, number: u64) -> String {
    let mut run = Run::new(name, true);
    let group = run.moved_key::<E>((3, 4), STANDARD, &[1, 2, 3, 4]);
    let mut ready = run.batch::<E>(&group, &[1, 2, 3, 4], number).unwrap();
    let left = ready.coordinator.left();
    run.out += &format!("{name} attempts left: {left:?}\n");
    let signed = sign(&mut run.meter, &mut ready, &left[..2], &[0; 8]).unwrap();
    signed.iter().for_each(|signature| assert_verifies(group.key.public_key(), b"", &[0; 8], signature));
    run.ended("two attempts", !signed.is_empty());
    run.out += &line(&format!("{name} signatures"), &signed.concat());
    let signed = sign_key_file(&mut run.meter, &mut ready, &group, &left[2..3]).unwrap();
    run.ended("key file", !signed.is_empty());
    run.out + &line(&format!("{name} signature on the key file"), &signed.concat())
}

/// Compares formed lines with a file of vectors/, or writes it afresh under WRITE_VECTORS=1.
pub fn held(file: &str, lines: &str) {
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    if std::env::var_os("WRITE_VECTORS").is_some() {
        std::fs::write(&path, lines).unwrap();
    }
    let stored = std::fs::read_to_string(&path).unwrap();
    stored.lines().zip(lines.lines()).for_each(|(stored, formed)| assert_eq!(stored, formed, "{file}"));
    assert_eq!(stored.len(), lines.len(), "{file}");
}
