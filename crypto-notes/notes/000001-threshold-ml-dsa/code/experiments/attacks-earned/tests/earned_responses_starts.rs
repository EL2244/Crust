//! Two sessions of one party on equal fresh bytes, beside cheaters at all other places. The token also reads the count
//! made, the date and two names, and the host waits for a later second before the first Commit.
#[path = "common/earned_responses_base.rs"]
mod base;
#[path = "common/earned.rs"]
mod common;
#[path = "common/earned_responses_fractions.rs"]
mod fractions;
#[path = "common/judge.rs"]
mod judge;

use attacks_earned::report;
use base::moves::{Count, count, victim};
use base::table::*;

const ROWS: [(u8, u64); 3] = [(201, 0b111), (203, 0b10110), (205, 0x7f)];
/// A start of the honest party, and the clock at its Commits.
type Life = (Start, u64);

/// Commits on draw number 1 of the honest party's source, earns the price in sessions on later draws, and runs the
/// first session up to the flags.
fn first_session(t: &mut Table) -> Option<Flags> {
    let i = victim(t);
    t.sources[i].1 = 0;
    let (s, r) = t.begin();
    let commits = t.round(&r).ok()?;
    t.sources[i].1 = 100 + t.sources[t.seats.len()].1;
    let row = t.c.group().row().clone();
    let need = t.credit() + row.price();
    t.earn(need.min(row.ceiling())).ok()?;
    let (s, refined) = t.refine(s, &commits).ok()?;
    t.flags(s, &refined).ok()
}
/// One life answers an attempt and ends. The second answers the attempt of the same number. With no second life the
/// first process serves again.
fn lives(key: &base::Key, set: u64, first: Life, second: Option<Life>, n: usize) -> (Table, Option<Vector>) {
    let i = ids(set)[0];
    let mut t = Table::seated(key, &format!("start {n}"), 0, set & (set - 1));
    let mut run = |life: Option<Life>, list: std::ops::Range<usize>| {
        if let Some((start, now)) = life {
            t.start(i, start);
            t.meet(set);
            t.now = now;
        }
        let f = first_session(&mut t)?;
        let x = list.into_iter().find_map(|j| t.pick(&f, j))?;
        let out = (t.bare(&f, i, &x).ok()?, x);
        t.expire(set, &f.handles);
        Some(out)
    };
    let both = run(Some(first), 0..3).and_then(|a| Some((run(second, a.1.j..a.1.j + 1)?, a)));
    let found = both.and_then(|(b, a)| t.share(&a.0, &a.1, &b.0, &b.1));
    (t, found)
}
fn over_rows(first: Life, second: Option<Life>) -> Count {
    let all = ROWS.map(|(row, set)| count(4, |n| lives(&base::Key::new(row, 0), set, first, second, n)));
    let sum = |f: fn(&Count) -> usize| all.iter().map(f).sum();
    Count {
        trials: sum(|c| c.trials),
        pairs: sum(|c| c.pairs),
        shares: sum(|c| c.shares),
        keys: sum(|c| c.keys),
    }
}
const FIRST: Life = (Start(1, 1, DATE), DATE + 1);

/// A copy with no state in it, or a second start with equal names and date, as after a clock that was set back.
#[test]
fn equal_bytes_date_and_names_give_the_key() {
    report(
        format!("equal names and date: {}", over_rows(FIRST, Some(FIRST))),
        "equal names and date: 10 pairs of responses in 12 trials, 10 true shares, 10 forgeries",
    );
}
#[test]
fn made_parts_the_commits_of_one_process() {
    report(
        format!("one process: {}", over_rows(FIRST, None)),
        "one process: 9 pairs of responses in 12 trials, 0 true shares, 0 forgeries",
    );
}
#[test]
fn the_date_parts_two_starts() {
    report(
        format!("a later date: {}", over_rows(FIRST, Some((Start(1, 1, DATE + 1), DATE + 2)))),
        "a later date: 6 pairs of responses in 12 trials, 0 true shares, 0 forgeries",
    );
}
#[test]
fn names_part_two_processes() {
    report(
        format!("another machine: {}", over_rows(FIRST, Some((Start(2, 1, DATE), DATE + 1)))),
        "another machine: 7 pairs of responses in 12 trials, 0 true shares, 0 forgeries",
    );
    report(
        format!("another process: {}", over_rows(FIRST, Some((Start(1, 2, DATE), DATE + 1)))),
        "another process: 8 pairs of responses in 12 trials, 0 true shares, 0 forgeries",
    );
}
/// Both lives lie within the second in which the first took up its key.
#[test]
fn the_wait_stops_a_start_within_one_tick() {
    let life = (Start(1, 1, DATE), DATE);
    report(
        format!("two starts in one second: {}", over_rows(life, Some(life))),
        "two starts in one second: 0 pairs of responses in 12 trials, 0 true shares, 0 forgeries",
    );
}
