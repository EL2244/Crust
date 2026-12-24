//! One copy of a process between Commit and Reveal, on one approved message.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::report;

/// The line in which each pair of responses of a copy gives the share, and none of processes that run apart.
fn all(name: &str, pairs: [usize; 3], key: bool) -> String {
    let count =
        |n, true_| base::moves::Count { trials: 4, pairs: n, shares: true_, keys: true_ * usize::from(key) };
    let (early, late, apart) = (count(pairs[0], pairs[0]), count(pairs[1], pairs[1]), count(pairs[2], 0));
    format!(
        "{name}: after Commit {early}; after Refine {late}; no copy 0 new replies to 6 requests; apart {apart}"
    )
}
fn on_row(row: u8, set: u64, trials: usize) -> String {
    let key = base::Key::new(row, 0);
    format!("row {row}: {}", base::moves::copies(&|name| base::moves::ready(&key, name, set, 1), trials))
}

#[test]
fn one_copy_gives_the_key_of_a_fixed_set_beside_all_others() {
    report(on_row(201, 0b111, 4), &all("row 201", [3, 3, 3], true));
    report(on_row(202, 0b111, 4), &all("row 202", [4, 4, 4], true));
}
#[test]
fn one_copy_gives_the_key_on_pieces_beside_two_of_five() {
    report(on_row(203, 0b10110, 4), &all("row 203", [4, 4, 4], true));
    report(on_row(204, 0b01011, 4), &all("row 204", [4, 4, 4], true));
}
#[test]
fn one_copy_gives_the_key_on_groups_beside_six_of_ten() {
    report(on_row(205, 0b10_1110_1101, 4), &all("row 205", [4, 4, 2], true));
}
#[test]
#[ignore = "time"]
fn one_copy_gives_the_key_beside_sixteen_of_twenty_five() {
    use base::moves::{After, apart, one_copy, ready};
    let key = base::Key::new(110, 0);
    let make = |name: &str| ready(&key, name, 0x1ffff << 5, 1);
    let lines = base::table::spread(2, |n| [one_copy, apart][n](&make, After::Refine, 1));
    let count = |n| base::moves::Count { trials: 1, pairs: 1, shares: n, keys: n };
    report(format!("row 110, one copy: {}", lines[0]), &format!("row 110, one copy: {}", count(1)));
    report(format!("row 110, apart: {}", lines[1]), &format!("row 110, apart: {}", count(0)));
}
/// The control with one cheater fewer. A copy of both honest signers gives the sum of their shares.
#[test]
fn a_second_honest_signer_keeps_the_key_unless_it_is_copied_too() {
    for (row, set, copied) in
        [(203, 0b10110, false), (203, 0b10110, true), (205, 0x7f, false), (205, 0x7f, true)]
    {
        let key = base::Key::new(row, 0);
        let count = base::moves::beside_a_second(&|name| base::moves::ready(&key, name, set, 2), copied, 4);
        let (line, gain) =
            (|x| format!("row {row}, second signer copied {copied}: {x}"), 2 * usize::from(copied));
        report(line(count), &line(base::moves::Count { trials: 4, pairs: 2, shares: gain, keys: gain }));
    }
}
/// On a fixed set the coordinator makes up the other signers, with no secret of the key.
#[test]
fn a_coordinator_with_no_cheater_reads_the_parts_of_a_fixed_set() {
    use base::moves::{After, copies, copy};
    use base::table::{DATE, Start, Table, add};
    for row in [201, 202] {
        let (key, other) = (base::Key::new(row, 0), base::Key::new(row, 1));
        let alone = |i: usize, name: &str| {
            let mut t = Table::new(&key, name);
            t.start(i, Start(i as u8, 1, DATE));
            (0..3).filter(|&a| a != i).for_each(|a| t.cheat(key.stand_in(&other, a)));
            t.meet(0b111);
            t.earn(1).expect("credit");
            t
        };
        let name = format!("row {row}, no cheater");
        report(format!("{name}: {}", copies(&|name| alone(1, name), 4)), &all(&name, [4, 4, 4], false));
        let part = |i| (0..).find_map(|n| copy(&|name| alone(i, name), After::Refine, n).1).expect("a part");
        let (mut sum, t) = (part(0), Table::new(&key, "judge"));
        add(&mut sum, &part(1));
        let two = t.forges(&sum);
        add(&mut sum, &part(2));
        let line = |a, b| format!("row {row}: copies of two parties forge {a}, of all three {b}");
        report(line(two, t.forges(&sum)), &line(false, true));
    }
}
