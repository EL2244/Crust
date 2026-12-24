//! rime-earned on its listed rows. The drivers of its tests serve under the crate's name.
extern crate self as rime_earned;
pub use earned::*;
#[path = "common/lines.rs"]
mod lines;

/// The two calls of a lying coordinator that the driver names, which no test here makes.
pub mod units {
    #[allow(missing_docs)]
    pub mod coordinator {
        use crate::{Abort, Coordinator, Session};
        pub fn expected(_: &Session, _: usize) -> [u8; 16] {
            unreachable!()
        }
        pub fn opened_by_a_liar(
            _: Session,
            _: &Coordinator,
            _: &[Vec<u8>],
        ) -> Result<(Session, Vec<Vec<u8>>), Abort> {
            unreachable!()
        }
    }
}
#[allow(dead_code, clippy::result_large_err)]
#[path = "common/earned.rs"]
mod common;

use common::world::{Halt, LEAD, NOW, World};
use common::{Keys, cores};
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence};
use std::cell::Cell;
use std::rc::Rc;

const ROWS: [u8; 9] = [1, 2, 5, 9, 10, 12, 13, 14, 17];
const SEEDS: Seeds = Seeds::Fixed("earned-without-lab");

fn key(row: u8, dealt: bool) -> Keys {
    let found = Row::find(row).expect("a row");
    let meter = &mut Meter::new(found.parties()).with_threaded_parties();
    let made = if dealt || found.kind() == Kind::Pieces {
        Keys::make(meter, row, SEEDS, cores() as u64)
    } else {
        common::runs::Keys::make(meter, &found, SEEDS, 1).map(Keys::Runs)
    };
    made.expect("a key")
}
#[test]
fn the_listed_rows_alone_are_found_and_described() {
    lines::listed(&earned_without_lab::earned_rows(), &ROWS);
    let mut v = lines::open("earned-descriptions", "Digests of a description on each row of rime-earned.");
    for row in ROWS.map(|r| Row::find(r).expect("a row")) {
        let all = |key: &dyn Fn(usize) -> Result<Vec<u8>, Abort>| {
            (0..row.parties()).map(|i| key(i).expect("keys")).collect::<Vec<_>>()
        };
        let made = match row.kind() {
            Kind::Fixed => {
                fixed_set::describe(&row, b"x", &all(&|i| fixed_set::identity_key(&SEEDS.get("own", i, 0))))
            }
            Kind::Pieces => pieces::describe(&row, &all(&|i| pieces::enrol(&SEEDS.get("own", i, 0)))),
            Kind::Groups => groups::describe(
                &row,
                &groups::Use::Runs,
                0,
                &all(&|i| groups::enrol(&SEEDS.get("own", i, 0))),
            ),
        };
        match row.kind() {
            Kind::Fixed => lines::reads(&made, 5, Abort::Malformed, |b| fixed_set::Relay::new(b).err()),
            Kind::Pieces => lines::reads(&made, 3, Abort::Malformed, |b| pieces::Relay::new(b).err()),
            Kind::Groups => lines::reads(&made, 2, Abort::Malformed, |b| groups::run::Relay::new(b).err()),
        }
        v.digest(&format!("row {}", row.number()), &made);
    }
    v.finish();
}
#[test]
fn keys_from_a_deal_and_from_a_run() {
    let mut v = lines::open("earned-keys", "A dealt key on row 13, and one from the five rounds.");
    for dealt in [true, false] {
        let keys = key(13, dealt);
        let g = keys.group();
        assert_eq!(keys.signer(0).group().gid(), g.gid());
        v.digest("public key", g.public_key());
        v.bytes("gid", g.gid());
    }
    v.finish();
}
fn flipped(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1;
    out
}
/// The two rounds of a fixed set that come before its key check.
#[test]
fn a_fixed_set_refuses_before_its_check() {
    use fixed_set::{KeyGen, Next, Relay};
    let seeds: Vec<[u8; 32]> = (0..9).map(|i| SEEDS.get("own", i, 0)).collect();
    let keys: Vec<_> = seeds.iter().map(|s| fixed_set::identity_key(s).expect("a key")).collect();
    let d = fixed_set::describe(&Row::find(1).expect("a row"), b"x", &keys);
    assert_eq!(KeyGen::start(&seeds[0], &d, &[0; 32]).err(), Some(Abort::Refused));
    // The runs before reply r, with the relay and the messages of round r.
    let before = |r| {
        let start = |s| KeyGen::start(s, &d, &[1; 32]).expect("a run").release();
        let (mut relay, mut all): (_, Vec<_>) =
            (Relay::new(&d).expect("a relay"), seeds.iter().map(start).collect());
        for _ in 1..r {
            let replies = relay.round(&all.iter().map(|x| x.1.clone()).collect::<Vec<_>>()).expect("replies");
            let step = |(x, m): ((KeyGen, _), Vec<u8>)| match x.0.reply(&m) {
                Ok(Next::Round(next)) => next.release(),
                _ => panic!("a round"),
            };
            all = all.into_iter().zip(replies).map(step).collect();
        }
        let (runs, sent): (Vec<_>, Vec<_>) = all.into_iter().unzip();
        (relay, runs, sent)
    };
    for r in [1, 2] {
        let (mut relay, mut runs, sent) = before(r);
        let mut list = sent.clone();
        list[3] = flipped(&sent[3], 96);
        assert!(relay.takes(4, &sent[3]) && !relay.takes(4, &list[3]));
        assert_eq!(relay.round(&list).err(), Some(Abort::Nobody));
        let reply = relay.round(&sent).expect("replies").remove(0);
        let mut ends = |b: &[u8]| runs.remove(0).reply(b).err();
        assert_eq!(ends(&flipped(&reply, 0)), Some(Abort::Nobody));
        assert_eq!(ends(&flipped(&reply, 96)), Some(Abort::Nobody));
        assert_eq!([ends(&reply[1..]), ends(&reply)], [Some(Abort::Malformed), None]);
    }
}
#[test]
fn runs_on_pieces_and_on_groups_refuse() {
    let mut parties = common::pieces::holders(&Row::find(5).expect("a row"), SEEDS).expect("holders");
    assert_eq!(common::pieces::start(&mut parties[0], &[0; 32]).err(), Some(Abort::Refused));
    let reply = parties.iter_mut().flat_map(|p| common::pieces::start(p, &[1; 32]).expect("an entry"));
    let reply: Vec<u8> = reply.collect();
    let mut step = |b: &[u8]| common::pieces::step(&mut parties[0], b, 1).err();
    assert_eq!([step(&[]), step(&flipped(&reply, 9))], [Some(Abort::Malformed), Some(Abort::Nobody)]);
    assert_eq!(step(&reply), None);
    // The own entry in the first reply to party 0, which then sends no second message.
    let (mut meter, sent) = (Meter::new(19).with_threaded_parties(), Rc::new(Cell::new(0)));
    let count = sent.clone();
    meter.tamper(move |hop, m| {
        count.set(count.get() + usize::from(hop.party == 0 && hop.from_party));
        Some(if (hop.step, hop.party, hop.from_party) == (1, 0, false) { flipped(&m, 0) } else { m })
    });
    let made = common::runs::Keys::make(&mut meter, &Row::find(13).expect("a row"), SEEDS, 1);
    assert_eq!((made.err(), sent.get()), (Some("Aborted(Nobody)".to_string()), 1));
}
/// Commit, Open and Refine need no file that serves.
#[test]
fn a_session_refuses() {
    let mut w = World::new(&key(13, true), &common::files::unit(), SEEDS, 0);
    let (set, gid) = (w.last_set(), w.gid());
    w.meet(set);
    let commit = [&[1], &gid[..], &[0; 8]].concat();
    assert_eq!(w.host(6).request(&LEAD, &[0; 48], NOW, &commit).err(), Some(Abort::Refused));
    assert_eq!(w.host(6).request(&[8; 32], &[1; 48], NOW, &commit).err(), Some(Abort::Refused));
    // The own digest in the request of Open, and the seed of another signer in that of Refine.
    for (step, at, why) in
        [(9, 0, None), (1, 145, Some(Abort::Coordinator)), (2, 121, Some(Abort::Coordinator))]
    {
        let mut meter = Meter::new(19).with_threaded_parties();
        let hit = (step, 6, false);
        meter.tamper(move |hop, m| {
            Some(if (hop.step, hop.party, hop.from_party) == hit { flipped(&m, at) } else { m })
        });
        let due = why.map(|x| Halt::Party(6, Silence::Aborted(x)));
        assert_eq!(w.open(&mut meter, set, Phase::Offline).err(), due);
    }
    w.host(7).withdraw_set(&gid, set);
    let refused = Halt::Party(7, Silence::Aborted(Abort::Refused));
    assert_eq!(w.open(&mut Meter::new(19).with_threaded_parties(), set, Phase::Offline).err(), Some(refused));
}
#[test]
fn lines_on_another_file_are_passed_over() {
    let run = |gid: &[u8], bytes: &[u8], signature: &str| {
        let framed = |x: &[u8]| [&(x.len() as u64).to_le_bytes(), x].concat();
        let fd = mldsa::Xof::labelled(b"x").with(&framed(gid)).with(&framed(bytes)).digest64();
        let mut v = lines::open("on-file", "A file of one byte, and a line that follows from it.");
        lines::OnFile::new(&mut v, "on-file", "file", &fd, [b"x", gid, bytes]).text("line", signature);
        v.finish();
    };
    let fails = |gid, bytes, signature| std::panic::catch_unwind(|| run(gid, bytes, signature)).is_err();
    if std::env::var("WRITE_VECTORS").is_err() {
        assert_eq!(fails(b"gid", b"2", "other"), std::env::var("SAME_FILES").is_ok());
        assert!(
            fails(b"gid", b"1", "other") && fails(b"GID", b"1", "stored") && fails(b"GID", b"2", "stored")
        );
    }
    run(b"gid", b"1", "stored");
}
#[test]
#[ignore = "it makes a file for each key"]
fn a_key_signs_on_a_new_file() {
    let mut v = lines::open("earned-runs", "A key, a file and a signature on three rows.");
    for row in [12, 13, 17] {
        let keys = key(row, row == 13);
        let mut w = World::new(&keys, &keys.file(cores()), SEEDS, 0);
        let (set, n) = (w.last_set(), w.hosts.len());
        let of = [&b"rime-earned/file"[..], &w.gid(), &w.file];
        let fd = w.coordinator.file().name();
        let mut v = lines::OnFile::new(&mut v, "earned-runs", &format!("row {row} file"), fd, of);
        let sig = w.sign(&mut Meter::new(n).with_threaded_parties(), set, b"ctx", b"m").expect("a signature");
        v.digest(&format!("row {row} signature"), &sig);
        v.text(&format!("row {row} sessions"), &format!("{} {}", w.begun, w.waits));
    }
    v.finish();
}
#[test]
#[ignore = "an hour and a half of a core"]
fn one_party_runs_its_whole_check() {
    let mut v = lines::open("earned-check", "The end of the key check of party 1 on row 5.");
    let mut parties = common::pieces::holders(&Row::find(5).expect("a row"), SEEDS).expect("holders");
    let start = |(i, p)| common::pieces::start(p, &SEEDS.get("run", i, 0)).expect("an entry");
    let mut sent: Vec<_> = parties.iter_mut().enumerate().map(start).collect();
    for _ in 1..7 {
        let reply = sent.concat();
        sent = parties.iter_mut().map(|p| common::pieces::step(p, &reply, 1).expect("an entry")).collect();
    }
    match common::pieces::step(&mut parties[0], &sent.concat(), cores() as u64) {
        Ok(signed) => v.digest("certification", &signed),
        Err(why) => v.text("refusal", &format!("{why:?}")),
    }
    v.finish();
}
