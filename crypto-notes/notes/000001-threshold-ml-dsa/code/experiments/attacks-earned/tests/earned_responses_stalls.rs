//! Spoiled sessions and spent credit. The coordinator is honest where a play does not say otherwise.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::report;
use base::table::*;
use rime_earned::groups::{self, probe};

const ROWS: [(u8, u64); 3] = [(201, 0b111), (203, 0b10110), (205, 0x7f)];
/// A table on which the last signer cheats, with the credit at the ceiling of 16.
fn table(row: u8, set: u64) -> Table {
    let last = 1 << set.ilog2();
    let mut t = Table::seated(&base::Key::new(row, 0), "stall", set ^ last, last);
    t.meet(set);
    t.earn(16).expect("credit");
    t
}
/// A session in which the coordinator can ask.
fn asking(t: &mut Table) -> (rime_earned::Session, Vec<Vec<u8>>) {
    loop {
        let f = t.session().expect("flags");
        if let Some(x) = f.session.and_then(|s| s.ask(&t.c)) {
            return x;
        }
    }
}

#[test]
fn a_flag_with_no_response_costs_the_others_the_price() {
    for (row, set) in ROWS {
        let ends = [true, false].map(|silent| {
            let mut t = table(row, set);
            let (s, r) = asking(&mut t);
            let mut replies = t.round(&r).expect("responses");
            if silent {
                replies.last_mut().expect("a reply").clear();
            }
            let end = s.responded(&t.c, &replies).map(|x| matches!(x.1, rime_earned::Answer::Signed(_)));
            (16 - t.credit(), end)
        });
        let line = format!(
            "credit spent and end with a silent signer {:?}, with its response {:?}",
            ends[0], ends[1]
        );
        report(
            line,
            "credit spent and end with a silent signer (4, Err(Nobody)), with its response (4, Ok(true))",
        );
    }
}
#[test]
fn cleared_flags_spoil_each_session_and_name_nobody() {
    for ((row, set), honest) in ROWS.into_iter().zip([12, 12, 3]) {
        let signed = [&[0, 1, 2][..], &[]].map(|less| {
            let mut t = table(row, set);
            let mut one = |_| {
                let (s, refined) = t.ahead().expect("refinements");
                let mut f = t.flags_less(s, &refined, less).expect("nobody is named");
                t.signatures(&mut f).expect("nobody is named").len().min(1)
            };
            (0..16).map(&mut one).sum::<usize>()
        });
        let line =
            |x: [usize; 2]| format!("row {row}: {} of 16 sessions sign, {} with true flags", x[0], x[1]);
        report(line(signed), &line([0, honest]));
    }
}
/// A stock of eight sessions opens at the ceiling and earns nothing.
#[test]
fn no_stock_serves_more_than_c_over_d_responses() {
    let mut t = table(201, 0b111);
    let stock: Vec<_> = (0..8).map(|_| t.session().expect("flags")).collect();
    let all = stock.iter().flat_map(|f| (0..3).map(move |j| (f, j)));
    let asks: Vec<_> = all.filter_map(|(f, j)| Some((f, t.pick(f, j)?))).collect();
    let given = asks.iter().filter(|(f, x)| t.respond(f, 0, x).is_ok()).count();
    report(format!("{given} responses to {} asks", asks.len()), "4 responses to 14 asks");
}
/// Two cheaters with one approved message ask for responses under the name of the coordinator, or under their own.
#[test]
fn a_false_name_drains_the_credit_of_the_coordinator() {
    for (name, expected) in [
        (LEAD, "false name true: credit 0 of 16 left, the coordinator waits true"),
        (OTHER, "false name false: credit 16 of 16 left, the coordinator waits false"),
    ] {
        let mut t = Table::seated(&base::Key::new(201, 0), "name", 1, 0b110);
        t.meet(0b111);
        t.earn(16).expect("credit");
        let (s, r) = asking(&mut t);
        t.account = name;
        let stock: Vec<_> = (0..3).map(|_| t.session().expect("flags")).collect();
        for f in &stock {
            (0..3).for_each(|j| drop(t.pick(f, j).map(|x| t.respond(f, 0, &x))));
        }
        t.account = LEAD;
        let (credit, replies) = (t.credit(), t.round(&r).expect("replies"));
        let waits =
            matches!(s.responded(&t.c, &replies).expect("an answer").1, rime_earned::Answer::Waiting(_));
        report(
            format!("false name {}: credit {credit} of 16 left, the coordinator waits {waits}", name == LEAD),
            expected,
        );
    }
}
/// A dealer copies the public key of another group into its record. An account that has a grant under this record
/// alone asks for Commits under the true key.
#[test]
fn a_copied_public_key_gains_no_ration() {
    let (key, other) = (base::Key::new(205, 0), base::Key::new(205, 1));
    let (common::Keys::Dealt(ours), common::Keys::Dealt(k)) = (&key.keys, &other.keys) else {
        panic!("deals")
    };
    let record = [&k.record[..262], &ours.record[262..]].concat();
    let string = probe::moved_string(&k.description, 0, &k.strings[0], &k.host_keys[0], &record);
    let kid = probe::name_of(&record);
    let copy = groups::load(&k.description, &kid, 0, &string, &k.host_keys[0]).expect("a key");
    let (mut t, stranger) = (Table::seated(&key, "ration", 1, 0), [9; 32]);
    assert!(t.host(0).take_up(copy, DATE) && t.host(0).admit(&stranger).is_ok());
    t.host(0).grant(&stranger, &kid, 30).expect("a grant");
    t.account = stranger;
    let served = (0..10).filter(|&n| t.send(0, &[&[1], &ours.kid[..], &[n; 8]].concat()).is_ok()).count();
    report(format!("{served} of 10 Commits under the true key"), "0 of 10 Commits under the true key");
}
