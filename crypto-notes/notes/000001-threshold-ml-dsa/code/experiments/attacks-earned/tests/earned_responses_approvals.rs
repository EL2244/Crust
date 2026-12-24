//! What one approval, a copied credit, T stores and the memory of a dealer give.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::{report, source};
use base::table::*;
use rime_earned::groups::{self, Deal, Receiver, probe};
use std::collections::BTreeSet;

/// Row 1 with a short key check, where party 0 is honest and has the credit for five responses.
fn nine() -> Table {
    let mut t = Table::seated(&base::Key::new(97, 0), "nine", 1, 0x1fe);
    t.meet(0x1ff);
    t.earn(5 * 19).expect("credit");
    t
}
/// The attempts that all have flagged.
fn open(f: &Flags) -> Vec<usize> {
    (0..f.bits[0].len()).filter(|&j| f.bits.iter().all(|b| b[j])).collect()
}

#[test]
fn one_approval_gives_four_signatures_in_a_session_and_more_in_further_ones() {
    let (mut t, mut all, mut each, mut fifth) = (nine(), BTreeSet::new(), Vec::new(), Vec::new());
    for _ in 0..4 {
        t.earn(5 * 19).expect("credit");
        let mut f = t.session().expect("flags");
        let made = t.signatures(&mut f).expect("signatures");
        each.push(made.len());
        all.extend(made);
        fifth.extend(open(&f).get(4).map(|&j| t.send(0, &Table::ask(&f, 0, &[j])).err()));
        t.expire(f.set, &f.handles);
    }
    let name = t.key.name();
    t.host(0).withdraw_message(&name, b"", APPROVED);
    let after = t.session().err();
    report(
        format!(
            "signatures by session {each:?}, {} unlike; a fifth ask {fifth:?}; after a withdrawal {after:?}",
            all.len()
        ),
        "signatures by session [4, 3, 3, 3], 13 unlike; a fifth ask [Some(Refused), Some(Refused), Some(Refused)]; after a withdrawal Some(Refused)",
    );
}
/// Two lines of a copy after Sign answer other attempts of one session. Each is then asked until it refuses.
#[test]
fn the_cap_of_four_holds_for_each_copy_alone() {
    let (mut a, mut b) = (nine(), nine());
    let mut f = loop {
        let f = a.session().expect("flags");
        if open(&f).len() > 5 {
            break f;
        }
        b.session().expect("flags");
    };
    let ((s, refined), all) = (b.ahead().expect("refinements"), open(&f));
    let mut g = b.flags_less(s, &refined, &all[..4]).expect("flags");
    assert!(a.heard == b.heard, "equal up to the copy");
    let (x, y) = (a.signatures(&mut f).expect("signatures"), b.signatures(&mut g).expect("signatures"));
    let (attempts, unlike) = (a.answered + b.answered, x.iter().chain(&y).collect::<BTreeSet<_>>().len());
    let end = |t: &mut Table, f: &Flags, list: &[usize]| {
        list.iter().find_map(|&j| t.send(0, &Table::ask(f, 0, &[j])).err())
    };
    let ends = [end(&mut a, &f, &all[4..]), end(&mut b, &g, &all[..4])];
    let line = format!("{attempts} attempts answered, {unlike} unlike signatures");
    report(
        format!("{line}; responses {} and {}, then {ends:?}", a.answered, b.answered),
        "6 attempts answered, 5 unlike signatures; responses 4 and 4, then [Some(Refused), Some(Refused)]",
    );
}
/// Eight idle copies of a process at the ceiling, or eight new processes, run two sessions each on bytes of their own.
#[test]
fn copied_credits_pay_for_responses_that_no_attempt_earned() {
    let key = base::Key::new(201, 0);
    for (copied, expected) in [
        (true, "copied true: 66 attempts opened, responses at a price of 108"),
        (false, "copied false: 48 attempts opened, responses at a price of 32"),
    ] {
        let lines = spread(8, |n| {
            let mut t = Table::seated(&key, "credit", 1, 0b110);
            t.meet(0b111);
            t.earn(if copied { 16 } else { 0 }).expect("credit");
            let before = t.opened;
            t.rename(0b1111, &format!("line {n}"));
            for _ in 0..2 {
                let f = t.session().expect("flags");
                (0..3).for_each(|j| drop(t.pick(&f, j).map(|x| t.respond(&f, 0, &x))));
            }
            (before, t.opened - before, t.answered)
        });
        let (opened, answered) =
            (lines[0].0 + lines.iter().map(|x| x.1).sum::<u64>(), lines.iter().map(|x| x.2));
        let paid = 4 * answered.sum::<u64>();
        assert!(paid <= opened + 8 * 16);
        report(
            format!("copied {copied}: {opened} attempts opened, responses at a price of {paid}"),
            expected,
        );
    }
}
#[test]
fn any_t_stores_give_the_key() {
    for (row, sets, expected) in [
        (201, vec![0b111], "row 201, 1 sets: T stores forge in 1, the shares of T - 1 in 0"),
        (
            203,
            (0..32u64).filter(|s| s.count_ones() == 3).collect(),
            "row 203, 10 sets: T stores forge in 10, the shares of T - 1 in 0",
        ),
        (
            205,
            vec![0x7f, 0x3f8, 0b10_1110_1101, 0b11_0101_1011],
            "row 205, 4 sets: T stores forge in 4, the shares of T - 1 in 0",
        ),
    ] {
        let key = base::Key::new(row, 0);
        let forges = |set: u64, read: u64| {
            let t = Table::seated(&key, "stores", 0, read);
            t.forges(&t.with_cheaters(vec![[0; 256]; t.c.group().row().format().params().l], set))
        };
        let (all, less) =
            (sets.iter().filter(|&&s| forges(s, s)), sets.iter().filter(|&&s| forges(s, s & (s - 1))));
        let line = format!(
            "row {row}, {} sets: T stores forge in {}, the shares of T - 1 in {}",
            sets.len(),
            all.count(),
            less.count()
        );
        report(line, expected);
    }
}
/// The seed and the fresh bytes of a dealer, beside the recorded asks and parcels, open all stores.
#[test]
fn the_seed_and_bytes_of_a_dealer_give_the_key() {
    let row = rime_earned::Row::find(205).expect("a row");
    let c = common::groups::Committee::new(&row, harness::seed::Seeds::Run(7), 1);
    let ask =
        |i: usize| Receiver::start(&c.seeds[i], &c.description, &source("link", i, 0)).expect("an ask").1;
    let (asks, fresh): (Vec<_>, [u8; 64]) = ((0..10).map(ask).collect(), source("deal", 0, 0));
    let deal = |bytes: &[u8; 64]| Deal::new(&c.dealer, &c.description, &asks, bytes).expect("a deal");
    let dealt = common::groups::hand_out(deal(&fresh), 10, 1).expect("parcels");
    let group = groups::group(&c.description, &dealt.kid, &dealt.record).expect("a group");
    let forges = |bytes: &[u8; 64]| {
        let read = probe::of_deal(&deal(bytes), &c.dealer, bytes);
        let shared: Vec<_> = read.iter().filter(|x| x.0 == "shared key").collect();
        let mut sum = vec![[0; 256]; 7];
        for i in 0..7 {
            let (ct, sealed) = (&dealt.parcels[i][..1568], &dealt.parcels[i][1568 + dealt.record.len()..]);
            let parts: [&[u8]; 4] = [group.description_id(), &(i as u16).to_le_bytes(), ct, &shared[i].1];
            let pad = common::steps::long("parcel-pad", &parts, 32 * 19 + 640 * 7);
            let store: Vec<u8> = pad.iter().zip(sealed).map(|(a, b)| a ^ b).collect();
            let w = fractions::weight(&[1, 2, 3, 4, 5, 6, 7], i as i64 + 1, 0);
            let share =
                |l: usize| mldsa::encode::unpack(&store, 32 * 19 + 640 * l, 20).map(|v| i64::from(v) * w);
            add(&mut sum, &(0..7).map(share).collect());
        }
        judge::forges(group.public_key(), &lifted(&centred(&sum, PRIME)))
    };
    report(
        format!("seed and bytes forge {}, the seed with other bytes {}", forges(&fresh), forges(&[1; 64])),
        "seed and bytes forge true, the seed with other bytes false",
    );
}
