//! Faults in sessions of rime-earned. Honest parties run the steps of the crate on its rows for tests, and the
//! coordinator lies. A fault strikes the memory or the registers of one honest party, and the adversary knows where. Most
//! faults are edits in variants/, so here their plays run with no fault, as controls.
#[path = "common/earned_faults_base.rs"]
mod base;
#[path = "common/judge.rs"]
mod judge;
#[path = "common/earned_faults_tools.rs"]
mod tools;

use attacks_earned::{report, source};
use base::common::world::{LEAD, NOW, World};
use base::plays::*;
use base::table::{Stores, Table, Turn};
use base::{fixed, groups, image_of, inner, keys, pieces};
use harness::seed::Seeds;
use rime_earned::hooks::slip_set;
use rime_earned::{Answer, Signer};
use tools::*;

const SEVEN: u64 = 0b111_1111;
/// Reports an outcome under a name.
#[track_caller]
fn says(name: &str, outcome: impl std::fmt::Display, expected: &str) {
    report(format!("{name}: {outcome}"), &format!("{name}: {expected}"));
}
const HIDDEN: &str = "hidden by the masks of honest signers";
const NO_SHARE: &str = "share found: no; beside the stores of the cheaters no forgery";

#[test]
fn nonce_of_a_fixed_set_shows_to_the_coordinator() {
    let t = &mut fixed();
    let judged = |t: &Table<base::common::Keys>, parts: Vec<Ints>| {
        let found = (0..3).filter(|&v| parts[v] == t.stores.share(v, t.set)).count();
        format!("{found} of 3 parts found; {}", t.signs(&plus(&plus(&parts[0], 1, &parts[1]), 1, &parts[2])))
    };
    let (counts, parts): (Vec<_>, Vec<_>) = (0..3).map(|v| no_draw(t, v, &[])).unzip();
    let line = format!("{counts:?} Commits; {}", judged(t, parts));
    let want = "[4, 4, 4] Commits; 0 of 3 parts found; no forgery";
    says("nonce, draw skipped at each party, fixed set, no cheater", line, want);
    let parts = (0..3).map(|v| no_copy(t, v, &[])).collect();
    says(
        "nonce, zero copy at each party, fixed set, no cheater",
        judged(t, parts),
        "0 of 3 parts found; no forgery",
    );
}
#[test]
fn nonce_shows_to_the_co_signers() {
    for (name, t) in [("pieces, 2 cheaters", &mut pieces()), ("groups, 6 cheaters", &mut groups(SEVEN))] {
        let corrupt = t.others(1);
        let (n, z) = no_draw(t, 1, &corrupt);
        let line = format!("{n} Commits; {}", share_and_key(t, 1, &z));
        says(&format!("nonce, draw skipped, {name}"), line, &format!("4 Commits; {NO_SHARE}"));
        let z = no_copy(t, 1, &corrupt);
        says(&format!("nonce, zero copy, {name}"), share_and_key(t, 1, &z), NO_SHARE);
    }
}

#[test]
fn place_of_a_pair_key_at_respond() {
    let t = &mut pieces();
    let read = t.held(0, &[2])[0].1;
    says("place at Respond, pieces, 1 cheater, its key", place(t, 0, (1, 2), &[2], Some(read)), HIDDEN);
    says("place at Respond, pieces, no cheater, masks cancel", place(t, 1, (0, 2), &[], None), HIDDEN);
    let (t, five) = (&mut groups(SEVEN), [2, 3, 4, 5, 6]);
    let read = t.held(0, &[3])[0].1;
    says("place at Respond, groups, 5 cheaters, key of one", place(t, 0, (1, 3), &five, Some(read)), HIDDEN);
    says(
        "place at Respond, groups, 5 cheaters, own place",
        place(t, 0, (1, 0), &five, Some(own_place(t, 0))),
        HIDDEN,
    );
    says(
        "place at Respond, groups, 4 cheaters, masks cancel",
        place(t, 2, (1, 3), &[0, 4, 5, 6], None),
        HIDDEN,
    );
}
#[test]
fn place_is_right_and_the_key_turns_to_zero() {
    says("zero key at Respond, pieces, 1 cheater", zero_key(&mut pieces(), 0, 1), HIDDEN);
    says("zero key at Respond, groups, 5 cheaters", zero_key(&mut groups(SEVEN), 0, 1), HIDDEN);
}
#[test]
fn place_of_a_pair_key_at_sign() {
    let (t, want) = (&mut pieces(), "Sign ends with Nobody");
    let read = t.held(0, &[2])[0].1;
    says("place at Sign, pieces, 1 cheater, its key", false_tag(t, 0, (1, 2), read, false), want);
    let read = t.held(0, &[3])[0].1;
    says(
        "list at Sign, 2 bits, pieces, 1 cheater outside the set",
        false_tag(t, 0, (2, 3), read, true),
        want,
    );
    let t = &mut groups(SEVEN);
    says(
        "place at Sign, groups, no cheater, own place",
        false_tag(t, 0, (1, 0), own_place(t, 0), false),
        want,
    );
}

#[test]
fn address_of_the_key() {
    let near = |row, a, b| [keys(row, a), keys(row, b)];
    says(
        "address, pieces beside fixed sets, no cheater",
        address(&mut pieces(), 0, &near(201, 0, 1), 128),
        HIDDEN,
    );
    says(
        "address, pieces beside pieces, 2 stores of the other key",
        address(&mut pieces(), 0, &near(203, 1, 2), 128),
        HIDDEN,
    );
    says(
        "address, groups beside fixed sets, no cheater",
        address(&mut groups(SEVEN), 0, &near(202, 0, 1), 128),
        HIDDEN,
    );
    says(
        "address, groups beside groups, 6 stores of the other key",
        address(&mut groups(SEVEN), 0, &near(205, 1, 2), 128),
        HIDDEN,
    );
}

/// Bit 22 of the last word of the matrix, by a hook of the crate.
fn last_word(name: &str, lasts: bool, struck: bool, want: &str) {
    let strike = |s: &mut Signer| assert!(!struck || inner::strike_group(inner::group_of(s), 1));
    let (a, b, c) = (&mut fixed(), &mut pieces(), &mut groups(SEVEN));
    let images = [image_of(a, 0), high_image(b.pk()), high_image(c.pk())];
    let (short, long, six) = ([(5, 4, 255, 22)], [(7, 6, 255, 22)], [1, 2, 3, 4, 5, 6]);
    let line = matrix(a, 0, &[], &images[0], (&short, &strike), lasts);
    says(&format!("matrix word, {name}, fixed set, no cheater"), line, want);
    let line = matrix(b, 0, &[1, 2], &images[1], (&short, &strike), lasts);
    says(&format!("matrix word, {name}, pieces, 2 cheaters"), line, want);
    let line = matrix(c, 0, &six, &images[2], (&long, &strike), lasts);
    says(&format!("matrix word, {name}, groups, 6 cheaters"), line, want);
}
#[test]
fn matrix_word_that_is_sound_again_before_open() {
    last_word("struck at Commit alone", false, true, "1 of 1 words found in session 1");
    last_word("sound", false, false, "0 of 1 words found in session 1");
}
#[test]
fn shown_finds_a_word_that_lasts() {
    last_word("lasting", true, true, "Open ends with Fault");
}
/// Four bits of the matrix for ML-DSA-65 on the seed of these rows, whose changes cancel in Shown. The first two stand
/// alone in their rows.
const FOUR: [Flip; 4] = [(4, 4, 17, 22), (5, 4, 188, 19), (2, 3, 144, 20), (2, 4, 250, 19)];
#[test]
fn four_bits_cancel_in_shown() {
    for n in [4, 3] {
        let one = |s: &mut Signer, (r, col, p, bit): Flip| {
            inner::strike_group(inner::group_of(s), 1 << 20 | r << 16 | col << 13 | p << 5 | bit as usize)
        };
        let laid = std::cell::Cell::new(0);
        let strike = |s: &mut Signer| laid.set(FOUR[..n].iter().filter(|&&f| one(s, f)).count());
        let t = &mut fixed();
        let image = image_of(t, 0);
        let line = matrix(t, 0, &[], &image, (&FOUR[..2], &strike), true);
        let name = format!("{n} lasting flips in the matrix, fixed set, no cheater");
        says(&name, format!("{} laid; {line}", laid.get()), "0 laid; 0 of 2 words found in session 3");
    }
}

#[test]
fn credit_and_its_place() {
    let want = |n| format!("8 Opens earn 6 responses at most; of {n} flagged attempts 4 are answered");
    says("bit of a credit, pieces", credit(&mut pieces(), 0), &want(17));
    let want = "a response leaves: yes; credit 9, then 5; the key with no Open has 0";
    says("place of a credit, pieces", ledger(&mut pieces(), 0, &keys(203, 1), 1), want);
}

#[test]
fn both_copies_of_the_set_at_rest() {
    for (both, want) in [(true, "response read"), (false, HIDDEN)] {
        let name =
            |x| format!("exchange in {} of the set, {x}", if both { "both copies" } else { "no copy" });
        says(&name("pieces, 1 + 1 corrupt"), exchange(&mut pieces(), 0, (1, 3), [both; 2]), want);
        says(&name("groups, 5 + 1 corrupt"), exchange(&mut groups(SEVEN), 0, (1, 7), [both; 2]), want);
    }
}
#[test]
fn both_copies_of_the_set_inside_respond() {
    says("loss in both copies, pieces, 1 cheater", loss(&mut pieces(), 0, 1, SETS), HIDDEN);
    says("loss in both copies, groups, 5 cheaters", loss(&mut groups(SEVEN), 0, 1, SETS), HIDDEN);
}
#[test]
fn second_copy_finds_a_fault_in_one() {
    let want = "Respond ends with Fault";
    for (name, t, c) in [("pieces, 1", &mut pieces(), 3), ("groups, 5", &mut groups(SEVEN), 7)] {
        says(
            &format!("exchange in one copy, {name} + 1 corrupt"),
            exchange(t, 0, (1, c), [true, false]),
            want,
        );
        says(&format!("loss in one copy inside Respond, {name} corrupt"), loss(t, 0, 1, 6), want);
    }
}

#[test]
fn three_bits_cancel_in_the_check_value() {
    let want = |n| {
        format!(
            "of 48 attempts {n} are flagged with no fault and {n} here, 0 of them refused by the sound test"
        )
    };
    says("3 flips in a rest, fixed set", rest(&mut fixed(), &mut fixed(), 0), &want(29));
    says("3 flips in a rest, pieces", rest(&mut pieces(), &mut pieces(), 0), &want(32));
    says("3 flips in a rest, groups", rest(&mut groups(SEVEN), &mut groups(SEVEN), 0), &want(37));
    let t = &mut fixed();
    t.session(&mut |_| ()).expect("a session");
    inner::strike_kept(&mut t.seats[0], 6, 1 << 63);
    let line = t.session(&mut |_| ()).err().unwrap_or("Open passes".into());
    says("2 of these flips, fixed set", line, "Open ends with Fault");
}
#[test]
fn check_value_finds_the_name_of_another_set() {
    let set = 0b11_1101_0101;
    says(
        "3 names of sets struck, groups, 6 cheaters",
        weight(&mut groups(set), true),
        "Open ends with Fault",
    );
    let want = "key found modulo 7: no, 5: no, 3: no; from all three no forgery";
    says("names of sets sound, groups, 6 cheaters", weight(&mut groups(set), false), want);
}

/// Party 1 has a flagged state. At the end of a later Open a lasting fault turns its pair keys to zero (1), the kind of
/// its row into that of a fixed set (2), or its secrets into those of a fixed set (3). No party cheats.
fn memory(t: &mut Table<base::common::Keys>, fault: u64) -> String {
    keys(201, 0).take_up(1, &mut t.seats[1], &|_| ());
    let s = t.flagged(1, &mut |_| ()).expect("a flag");
    t.drops = true;
    _ = t.session(&mut |x: Turn| {
        if (x.step, x.place) == (2, 1) {
            slip_set(MEMORY, fault)
        }
    });
    let sound = rime_earned::units::session::sound(t.seats[1].signer(&t.gid()).expect("a key"));
    let j = s.flags(1)[0];
    let x = t.ask(s, 1, j, |_, _| ());
    let zeros = t.others(1).into_iter().map(|l| (l, [0; 32])).collect();
    let hashed = t.others(1).into_iter().map(|l| (l, kappa(&t.gid(), 1, l as u16, &[0; 32]))).collect();
    format!("{}; {}", if sound { "no fault" } else { "struck" }, t.reads(1, x, &[zeros, hashed]))
}
#[test]
fn paired_and_a_lasting_fault() {
    let want = format!("no fault; {HIDDEN}");
    for (fault, name) in [(1, "pair keys"), (2, "kind of row"), (3, "kind of secrets")] {
        says(&format!("{name}, pieces, no cheater"), memory(&mut pieces(), fault), &want);
        says(&format!("{name}, groups, no cheater"), memory(&mut groups(SEVEN), fault), &want);
    }
}

/// Three hosts on replicated pieces. The first also holds a key of a fixed set, under which the account has a ration for one Commit.
fn hosts() -> (World, Digest) {
    let mut w = World::new(&keys(203, 0), &base::common::files::stored(), Seeds::Run(7), 0);
    let (other, gid) = (keys(201, 0).signer(0), w.gid());
    let second = *other.group().gid();
    w.meet(0b111);
    assert!(w.host(0).take_up(other, NOW - 1) && w.host(0).grant(&LEAD, &second, 3).is_ok());
    (1..3).for_each(|i| w.host(i).approve_message(&gid, b"", b"m"));
    (w, second)
}
/// One round. At the first host, read number n of the key finds the place of the other key.
fn round(w: &mut World, requests: &[Vec<u8>], n: u64) -> Result<Vec<Vec<u8>>, String> {
    w.begun += 1;
    let mut one = |i: usize| {
        let fresh = source("host", i, w.begun);
        slip_set(HOST, if i == 0 { n } else { 0 });
        let reply = w.host(i).request(&LEAD, &fresh, NOW, &requests[i]);
        slip_set(0, 0);
        reply.map_err(|why| format!("step {} ends with {why:?}", requests[i][0]))
    };
    (0..3).map(&mut one).collect()
}
/// The first host approves the message, and withdraws it behind Reveal, where the fault strikes its note of the message.
fn withdrawn(w: &mut World) -> Result<Option<Vec<u8>>, String> {
    let gid = w.gid();
    let (s, r) = w.coordinator.begin(0b111, &source("host session", 0, w.begun)).expect("a session");
    let x = round(w, &r, 0)?;
    let (s, r) = s.committed(w.lead(), &x).expect("sums");
    let x = round(w, &r, 0)?;
    let (s, r) = s.opened(w.lead(), &x).expect("offsets");
    let x = round(w, &r, 0)?;
    let (s, r) = s.refined(w.lead(), &x).and_then(|s| s.reveal(w.lead(), b"", b"m")).expect("a message");
    w.host(0).approve_message(&gid, b"", b"m");
    let x = round(w, &r, 2)?;
    w.host(0).withdraw_message(&gid, b"", b"m");
    let (s, r) = s.revealed(w.lead(), &x).expect("seeds");
    let x = round(w, &r, 0)?;
    let Some((s, r)) = s.flagged(w.lead(), &x).expect("flags").ask(w.lead()) else { return Ok(None) };
    let x = round(w, &r, 0)?;
    Ok(if let Ok((_, Answer::Signed(sig))) = s.responded(w.lead(), &x) { Some(sig) } else { None })
}
#[test]
fn host_reads_the_row_of_another_key() {
    let w = &mut hosts().0;
    let first = (1..=12).map(|n| (n, withdrawn(w))).find(|x| x.1 != Ok(None)).expect("an end");
    let signed = |sig: Option<Vec<u8>>| {
        harness::stock::verifies(w.lead().group().public_key(), b"", b"m", &sig.expect("one"))
    };
    let line = first
        .1
        .map(|sig| format!("after {} faults the withdrawn message is signed: {}", first.0, signed(sig)));
    says("host, note of a message", line.unwrap_or_else(|why| why), "step 5 ends with Refused");
    // A grant of 0 stops the Commits under a key.
    for (name, at_grant, at_commit) in [("ration at Commit", 0, 1), ("grant of 0", 1, 0)] {
        let (mut w, second) = hosts();
        let gid = w.gid();
        slip_set(HOST, at_grant);
        w.host(0).grant(&LEAD, &gid, 0).expect("a grant");
        let mut commit = |key: &Digest, n| {
            slip_set(HOST, n);
            let reply =
                w.host(0).request(&LEAD, &source("host", 0, 0), NOW, &[&[1][..], key, &[0; 8]].concat());
            slip_set(0, 0);
            if reply.is_ok() { "served" } else { "refused" }
        };
        let line = format!(
            "Commit under the stopped key {}, under the other key {}",
            commit(&gid, at_commit),
            commit(&second, 0)
        );
        says(
            &format!("host, {name}"),
            line,
            "Commit under the stopped key refused, under the other key served",
        );
    }
}
