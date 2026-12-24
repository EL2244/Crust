//! Freshet: false spares, false rows and false names. Honest parties and, where a play says so, the coordinator run
//! the calls of the crate. A slip is a fault of a host around these calls.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/dealing.rs"]
mod dealing;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::outcome;
use common::lie::first_votes;
use common::{Committee, FIRST, Session, committee, message};
use dealing::{Each, Ended, Hooks, States, World, as_sent, calm, coins, honest, views};
use freshet::lock::value_at;
use freshet::prepare::coordinator::{Checking, Fault, relay};
use freshet::prepare::deal::Dealing;
use freshet::prepare::label;
use freshet::prepare::party::{Deal, Joined, hello};
use freshet::prepare::shape::{HIGH_TESTS, SPOT_TESTS, VIEW};
use freshet::prepare::{Shape, spares};
use freshet::{Rows, Setting};
use harness::seed::Seeds;
use mldsa::ring::{add, mul, sub};
use quorum_lock::field::decode;
use range_keys::wire::{get_values, put_values};
use support::shape;

fn small(n: usize) -> Shape {
    shape(n, n, 2, 1)
}

fn first_and_last(s: &Setting) -> Vec<usize> {
    [1].into_iter().chain(s.t + 2..=s.n).collect()
}

fn vanishing(points: &[usize], at: u32) -> u32 {
    points.iter().fold(1, |z, &x| mul(z, sub(at, x as u32)))
}

fn changed(bytes: &mut Vec<u8>, count: usize, change: impl FnOnce(&mut [u32])) {
    let mut values = get_values(bytes, count).unwrap();
    change(&mut values);
    bytes.clear();
    put_values(bytes, &values);
}

/// Names, and views that all holders sign or fail to sign.
fn ended(c: &Committee, end: Result<Ended, (Fault, Vec<u8>)>) -> String {
    match end {
        Err((fault, mut named)) => {
            named.sort();
            format!("named {named:?}, the session ends ({fault:?})")
        }
        Ok(Ended { named, passing, made }) => {
            let (mut s, holders) = made.unwrap();
            let (signed, spoiled) = views(c, &mut s, &holders);
            format!(
                "named {named:?}, {passing} dealers pass, {signed} views signed, {} spoiled",
                spoiled.len()
            )
        }
    }
}

/// Dealer 1 moves the slots of all its lots by a polynomial that vanishes at f + 1 honest points. The corrupt parties
/// move their sums back, so that T sums fit the true slots. With "again" the host examines the dealers once more after
/// the showings, and plans on these results.
fn moved_slots(n: usize, again: bool) -> String {
    let c = committee(n, Seeds::Fixed("moved slots"));
    let (mut w, p, checking) = World::start(&c, small(n), &first_and_last(&c.setting));
    let roots: Vec<_> = (2..c.setting.f + 3).collect();
    let p = w.deal(p, |w: &World, i, d: &mut Dealing| {
        for s in 0..w.g.setting.slots * usize::from(i == 1) {
            let (delta, len) = (vanishing(&roots, w.g.setting.slot(s)), d.high[s].len() - HIGH_TESTS);
            d.high[s][..len].iter_mut().for_each(|x| *x = add(*x, delta));
        }
    });
    let mut back = |w: &World, round: u8, deal: &[u8; 64], replies: &mut Each| {
        for &l in w.corrupt.iter().filter(|_| round == 6) {
            let (ones, mut sums) = (vec![1; w.g.width() * w.shape.spares()], Vec::new());
            spares::sums(&w.g, &ones, &spares::weights(&w.g, &w.shape, deal, 1), &mut sums);
            let at = n * w.shape.opened();
            changed(&mut replies[l - 1], at + SPOT_TESTS * n, |values| {
                for r in 0..SPOT_TESTS {
                    values[at + r] = sub(values[at + r], mul(vanishing(&roots, l as u32), sums[r]));
                }
            });
        }
    };
    let mut results = |w: &World, judging: &freshet::prepare::coordinator::Judging, examined: &mut Vec<_>| {
        if again {
            *examined = (0..judging.dealers()).map(|j| judging.examine(&w.g, j)).collect();
        }
    };
    ended(&c, honest(&mut w, p, checking, as_sent, Hooks { replies: &mut back, results: &mut results }))
}

#[test]
fn slots_moved_past_a_quorum_of_sums() {
    outcome("freshet-moved-slots", &[4, 7, 10, 16].map(|n| format!("N = {n}: {}", moved_slots(n, false))));
}

#[test]
fn a_slip_on_results() {
    let play = |n| [("the last results", false), ("results from before the showings", true)].map(|x| (n, x));
    let line = |(n, (what, again))| format!("N = {n}, {what}: {}", moved_slots(n, again));
    outcome("freshet-slip-on-results", &[4, 7, 10].into_iter().flat_map(play).map(line).collect::<Vec<_>>());
}

/// Nobody is corrupt. A reply of party 2 in a first attempt comes late, while the host waits for its reply to the
/// same round of the second attempt. The host takes it in that place, or drops it.
fn late_reply(n: usize, round: u8, taken: bool) -> String {
    let c = committee(n, Seeds::Fixed("late reply"));
    let mut late = Vec::new();
    let mut run = |attempt: u8| {
        let (mut w, p, checking) = World::start(&c, Shape { attempt, ..small(n) }, &[]);
        let p = w.deal(p, |_, _, _| ());
        let mut link = |_: &World, at: u8, _: &[u8; 64], replies: &mut Each| match (at == round, attempt) {
            (true, 0) => late = std::mem::take(&mut replies[1]),
            (true, _) => replies[1] = if taken { late.clone() } else { Vec::new() },
            _ => (),
        };
        honest(&mut w, p, checking, as_sent, Hooks { replies: &mut link, results: &mut |_, _, _| () })
    };
    let _ = run(0);
    let how = if taken { "taken" } else { "dropped" };
    format!("N = {n}, a late reply of round {round}, {how}: {}", ended(&c, run(1)))
}

#[test]
fn a_late_reply() {
    let cases = [(4, 6), (4, 8), (7, 6), (7, 8)];
    let got: Vec<_> =
        cases.iter().flat_map(|&(n, round)| [true, false].map(|x| late_reply(n, round, x))).collect();
    outcome("freshet-late-reply", &got);
}

/// A second dealing of the corrupt party 1, under the same one-time key, on the seed of this number.
fn second_dealing(w: &World, number: u64, cheat: impl Fn(&mut Dealing)) -> Deal {
    let own = |round| w.own(round, 1);
    let (greeted, _) = hello(&w.g, 1, &own(1).0, &own(1).1).unwrap();
    let (joined, ..) = greeted.join(&w.g, &w.shape, &w.lives, &own(2).0, &own(2).1).unwrap();
    let mut drawn = joined.draw(&w.g, &w.invitations[0], &own(number).0, &own(number).1).unwrap();
    cheat(&mut drawn.dealing);
    drawn.seal(&w.g).unwrap().1
}

/// Dealer 1 seals two fronts, and the coordinator takes the first. The second has a false point for party 2 and goes
/// to it alone, or it is a true dealing that goes to all. The hosts of the parties read it, or the one that was taken.
fn second_front(n: usize, all: bool, slip: bool) -> String {
    let c = committee(n, Seeds::Fixed("second front"));
    let (mut w, p, checking) = World::start(&c, shape(n, n, 4, 3), &[1]);
    let p = w.deal(p, |_, _, _| ());
    let other = second_dealing(&w, 10, |d| d.low[1][0] = add(d.low[1][0], u32::from(!all)));
    let shown = |w: &World, l: usize, i: usize| match slip && i == 1 && (all || l == 2) {
        true => Some((other.front.clone(), other.parcels[l - 1].clone())),
        false => w.sent(l, i),
    };
    let end = honest(
        &mut w,
        p,
        checking,
        shown,
        Hooks { replies: &mut |_, _, _, _| (), results: &mut |_, _, _| () },
    );
    let (to, read) = (if all { "all" } else { "party 2" }, if slip { "read" } else { "not read" });
    format!("N = {n}, a second front for {to}, {read}: {}", ended(&c, end))
}

#[test]
fn a_slip_on_fronts() {
    let cases = [(4, false), (4, true), (7, false), (7, true)];
    let got: Vec<_> =
        cases.iter().flat_map(|&(n, all)| [true, false].map(|x| second_front(n, all, x))).collect();
    outcome("freshet-slip-on-fronts", &got);
}

/// Party 1 adds to its shares of a seed of dealer 2 an error that both secret sums of the decoder miss. It knows the
/// coordinator's seed, or it guesses one.
fn passing_lie(n: usize, known: bool) -> String {
    let c = committee(n, Seeds::Fixed("passing lie"));
    let (mut w, p, checking) = World::start(&c, small(n), &[1]);
    let p = w.deal(p, |_, _, _| ());
    let mut lie = |w: &World, round: u8, _: &[u8; 64], replies: &mut Each| {
        if round == 6 {
            let (len, at) = (n * w.shape.opened(), w.shape.opened());
            let weights = label::coins(&if known { coins(w, 6) } else { [0; 64] }, 2 * len);
            let (a, b) = (&weights[at..at + 3], &weights[len + at..len + at + 3]);
            let cross =
                |k: usize| sub(mul(a[(k + 1) % 3], b[(k + 2) % 3]), mul(a[(k + 2) % 3], b[(k + 1) % 3]));
            changed(&mut replies[0], len + SPOT_TESTS * n, |v| {
                (0..3).for_each(|k| v[at + k] = add(v[at + k], cross(k)))
            });
        }
    };
    let end = honest(&mut w, p, checking, as_sent, Hooks { replies: &mut lie, results: &mut |_, _, _| () });
    format!("N = {n}, the seed is {}: {}", if known { "known" } else { "guessed" }, ended(&c, end))
}

#[test]
fn a_false_share_that_passes_both_sums() {
    let got: Vec<_> = [4, 7, 10].into_iter().flat_map(|n| [true, false].map(|x| passing_lie(n, x))).collect();
    outcome("freshet-passing-lie", &got);
}

/// What the rows of party N are worth: all holders vote, and then T parties with N among them.
fn rows_of_the_last(c: &Committee, w: &World, made: Option<(Session, Vec<usize>)>) -> String {
    let (st, (mut s, holders)) = (&c.setting, made.unwrap());
    if !holders.contains(&st.n) {
        return format!("N = {}: {}; the party does not vouch", st.n, w.refusals());
    }
    let m = message(FIRST, b"block");
    let votes = first_votes(&mut s, &m, &holders);
    let gather = |from: usize| {
        let mut rows = Rows::new(st, &s.table.tab, &m);
        votes[from..].iter().rev().for_each(|(i, vote)| rows.add(st, *i, vote).unwrap());
        let opened = rows.open(st, &holders.iter().rev().copied().collect::<Vec<_>>());
        (opened, rows.tally.false_rows(st))
    };
    let (opened, named) = gather(0);
    let poly = decode(&opened.unwrap().0, 64, st.f + 1).unwrap();
    let dig = freshet::label::digest(&s.table.tab, &m);
    let fits = freshet::label::check(&dig, 0, st.n as u8, &value_at(&poly, st.n)) == votes[st.n - 1].1[..32];
    let quorum = gather(st.f).0.is_some();
    format!(
        "N = {}: it vouches; false rows {named:?}; its check fits: {fits}; T votes with it open: {quorum}",
        st.n
    )
}

/// A session in which all are counted, and the columns for party N, which is outside the base, change on the way.
fn columns_changed(n: usize, corrupt: usize, change: impl Fn(&World, usize, &mut Vec<u8>)) -> String {
    let c = committee(n, Seeds::Fixed("columns"));
    let all = c.all();
    let (mut w, p, _): (_, States<Joined>, Checking) = World::start(&c, small(n), &all[..corrupt]);
    let p = w.deal(p, |_, _, _| ());
    let (p, _) = w.check(p, as_sent);
    let (request, deal) = w.count(1, &all);
    let (p, echoes) = w.echo(p, &w.to_all(&request));
    let (p, _, mut columns) = w.spares(p, &relay(&w.g, &echoes));
    (1..n).for_each(|l| change(&w, l, &mut columns[l - 1][n - 1]));
    let made = w.finish(p, &deal, (&all[..c.setting.f + 1], &all), &columns);
    rows_of_the_last(&c, &w, made)
}

fn moved(w: &World, column: &mut Vec<u8>) -> Vec<u8> {
    let stamp = column.split_off(column.len() - 32);
    changed(column, VIEW * w.shape.views, |values| values[0] = add(values[0], 1));
    stamp
}

/// A relay with no key adds one to the same value in all columns.
#[test]
fn a_relay_moves_all_columns() {
    let play = |n| {
        columns_changed(n, 0, |w, _, column| {
            let stamp = moved(w, column);
            column.extend(stamp);
        })
    };
    outcome("freshet-moved-columns", &[4, 7, 10].map(play));
}

/// The corrupt parties send false columns under true stamps, and the coordinator holds the others back.
#[test]
fn few_senders_of_columns() {
    let play = |n: usize| {
        columns_changed(n, (n - 1) / 3, |w, l, column| match w.corrupt.contains(&l) {
            true => {
                moved(w, column);
                let stamp = label::stamp(&w.link(l, n), column);
                column.extend(stamp);
            }
            false => column.clear(),
        })
    };
    outcome("freshet-few-columns", &[4, 7, 10].map(play));
}

/// The corrupt parties of the base send no column.
#[test]
fn silent_senders_of_columns() {
    let silent = |w: &World, l: usize, column: &mut Vec<u8>| {
        if w.corrupt.contains(&l) {
            column.clear();
        }
    };
    outcome("freshet-silent-columns", &[4, 7, 10].map(|n| columns_changed(n, (n - 1) / 3, silent)));
}

#[test]
fn the_drivers_end_in_calm() {
    let c = committee(7, Seeds::Fixed("calm"));
    let (mut w, p, checking) = World::start(&c, small(7), &[]);
    let p = w.deal(p, |_, _, _| ());
    assert_eq!(ended(&c, calm(&mut w, p, checking)), "named [], 7 dealers pass, 7 views signed, 0 spoiled");
    assert!(
        columns_changed(7, 0, |_, _, _| ())
            .ends_with("rows []; its check fits: true; T votes with it open: true")
    );
}
