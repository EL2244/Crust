//! Test vectors, which reference/check.py computes again from the specification. WRITE_VECTORS=1 writes them anew.
mod common;

use common::Keys;
use common::world::{LEAD, World, ids};
use harness::seed::Seeds;
use harness::vectors::{Vectors, digest, read};
use harness::{Meter, hex};
use rime_earned::vectors::text;
use std::cell::RefCell;
use std::rc::Rc;

/// The messages of one round in one direction, under a name, and the indices that requests of Refine name.
#[derive(Default)]
struct Log {
    rounds: Vec<(String, Vec<u8>)>,
    choices: Vec<Vec<u8>>,
}

/// A meter that joins the digests of the messages of each round, in the order of the parties.
fn recording(n: usize, t: usize, log: &Rc<RefCell<Log>>) -> Meter {
    let (mut meter, log, mut last) = (Meter::new(n), log.clone(), usize::MAX);
    meter.tamper(move |hop, b| {
        // Expire holds a handle from a reply to Commit, and each request is longer.
        if hop.phase != harness::Phase::Keygen && !hop.from_party && b.len() == 64 {
            return Some(b);
        }
        let name = format!("{:?} {} {}", hop.phase, hop.step, if hop.from_party { "from" } else { "to" });
        let mut log = log.borrow_mut();
        if log.rounds.last().is_none_or(|x| x.0 != name) || hop.party <= last {
            if hop.phase != harness::Phase::Keygen && !hop.from_party && b[0] == 3 {
                log.choices.push(b[73 + 48 * t..].to_vec());
            }
            log.rounds.push((name, Vec::new()));
        }
        last = hop.party;
        log.rounds.last_mut().unwrap().1.extend(digest(&b));
        Some(b)
    });
    meter
}

/// What the parties store, joined.
fn stored(keys: &Keys) -> Vec<u8> {
    match keys {
        Keys::Fixed(k) => k.data.clone(),
        Keys::Pieces(k) => {
            k.disks.iter().flat_map(|d| [d.store.clone(), d.marks.concat()].concat()).collect()
        }
        Keys::Dealt(k) => k.strings.concat(),
        Keys::Runs(k) => k.strings.concat(),
    }
}

/// A key, then one signature for each entry of the plan: the parties whose processes end first, the signers and the
/// spare sessions. It gives the lines if the first run of key generation ends well and the first two signatures wait.
fn lines(row: u8, kind: &str, plan: &[(u64, u64, usize)], number: u64) -> Option<Vec<(String, String)>> {
    let found = rime_earned::Row::find(row).unwrap();
    let (n, t, log) = (found.parties(), found.threshold(), Rc::new(RefCell::new(Log::default())));
    let (seeds, mut out) = (Seeds::Run(number), Vec::new());
    let mut put = |name: &str, value: String| out.push((name.to_string(), value));
    put("row", row.to_string());
    put("run", number.to_string());
    put("keys", kind.to_string());
    let make = if kind == "rounds" { Keys::with_no_dealer } else { Keys::make };
    let keys = make(&mut recording(n, t, &log), row, seeds, 1).unwrap();
    let mut w = World::new(&keys, &common::files::stored(), seeds, 0);
    put("public key", hex(&digest(w.coordinator.group().public_key())));
    put("description", hex(w.coordinator.group().description_id()));
    put("gid", hex(&w.gid()));
    put("file name", hex(w.coordinator.file().name()));
    put("stored", hex(&digest(&stored(&keys))));
    let mut fits = log.borrow().rounds.iter().filter(|x| x.0 == "Keygen 0 to").count() == 1;
    for (m, &(ended, set, spare)) in plan.iter().enumerate() {
        put("plan", text([ended, set, spare as u64]));
        w.crash(ended);
        w.spare = spare;
        let waits = w.waits;
        let sig = w.sign(&mut recording(n, t, &log), set, b"ctx", &(m as u64).to_le_bytes()).unwrap();
        log.borrow_mut().choices.drain(..).for_each(|c| put("choice", hex(&c)));
        put("signature", hex(&digest(&sig)));
        let gid = w.gid();
        put("credits", text(ids(set).iter().map(|&i| w.host(i).process().credit(&gid, &LEAD))));
        put("counts", text([w.begun, w.used, w.asks, w.waits]));
        fits &= m > 1 || w.waits > waits;
    }
    log.borrow().rounds.iter().for_each(|(name, b)| put(name, hex(&digest(b))));
    fits.then_some(out)
}
/// The lines of the stored run, or of the first run that fits if the file is written anew.
fn run(file: &str, row: u8, kind: &str, plan: &[(u64, u64, usize)]) {
    let head =
        "All seeds follow from the number of the run. Rounds join the SHAKE256 digests of their messages.";
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    let mut v = Vectors::open(&path, head);
    let stored = v.stored("gid").map(|_| read(&path)[1].1.parse().unwrap());
    let mut numbers = stored.map_or(0..200, |number| number..number + 1);
    let found = numbers.find_map(|number| lines(row, kind, plan, number)).expect("a run that fits");
    found.iter().for_each(|(name, value)| v.text(name, value));
    v.finish();
}

#[test]
fn a_fixed_set_in_the_format_65() {
    run("fixed-65.txt", 201, "fixed", &[(0, 0b111, 0), (0b010, 0b111, 0), (0, 0b111, 2)]);
}
#[test]
fn a_fixed_set_in_the_format_87() {
    run("fixed-87.txt", 202, "fixed", &[(0, 0b111, 0), (0b111, 0b111, 0)]);
}
#[test]
fn replicated_pieces_with_a_check() {
    run("pieces-65.txt", 203, "pieces", &[(0, 0b10101, 0), (0b00100, 0b01110, 0), (0, 0b10101, 1)]);
}
#[test]
fn replicated_pieces_with_no_check() {
    run("pieces-87.txt", 204, "pieces", &[(0, 0b01011, 0), (0b01000, 0b11001, 0)]);
}
#[test]
fn a_dealt_key_on_groups_of_two() {
    run("deal.txt", 205, "deal", &[(0, 0b0101101111, 0), (0b10, 0b1111110010, 0)]);
}
#[test]
fn a_key_on_groups_of_three_from_five_rounds() {
    run("rounds.txt", 206, "rounds", &[(0, 0b1110110101, 0), (0b10000, 0b1110110101, 0)]);
}

#[test]
fn keys_take_the_matrix_that_their_run_draws() {
    let head =
        "Key generation on rows with their own rho, on the seeds of run 0. Long values are SHAKE256 digests.";
    let mut v = Vectors::open(format!("{}/vectors/keys.txt", env!("CARGO_MANIFEST_DIR")), head);
    for row in 211..217 {
        let make = if row == 216 { Keys::with_no_dealer } else { Keys::make };
        let n = rime_earned::Row::find(row).unwrap().parties();
        let keys = make(&mut Meter::new(n), row, Seeds::Run(0), 1).unwrap();
        let g = keys.group();
        assert_ne!(g.public_key()[..32], [1; 32]);
        v.bytes(&format!("{row} rho"), &g.public_key()[..32]);
        v.digest(&format!("{row} public key"), g.public_key());
        v.bytes(&format!("{row} gid"), g.gid());
        v.digest(&format!("{row} stored"), &stored(&keys));
        if let Keys::Fixed(k) = &keys {
            v.digest(&format!("{row} marks"), &k.marks);
        }
    }
    v.finish();
}
#[test]
fn shares_meet_their_vectors() {
    let head =
        "Digests of keys, rests, answers and hits on replicated pieces, which src/pieces/probe.rs forms.";
    let mut v = Vectors::open(format!("{}/vectors/shares.txt", env!("CARGO_MANIFEST_DIR")), head);
    rime_earned::pieces::probe::lines().iter().for_each(|(name, value)| v.digest(name, value));
    v.finish();
}
#[test]
fn the_parts_meet_their_vectors() {
    let head = "Values of single functions, which src/vectors.rs forms. Long values are SHAKE256 digests.";
    let mut v = Vectors::open(format!("{}/vectors/parts.txt", env!("CARGO_MANIFEST_DIR")), head);
    let (mut lines, stored) = (Vec::new(), common::files::stored());
    rime_earned::vectors::of_no_row(&mut lines);
    for row in (1..32).filter(|&r| rime_earned::Row::find(r).is_some()) {
        rime_earned::vectors::of_row(row, &stored, &mut lines);
    }
    lines.iter().for_each(|(name, value)| v.text(name, value));
    v.finish();
}
