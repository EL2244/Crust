//! Varve on a log with two branches: the echo, the name of the run and the keys of posts. Honest members run the calls
//! of the crate. The adversary runs the log and f members, each in both branches, and reads all posts.
#[path = "../../../varve/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;

use attacks_varve_freshet::outcome;
use common::{Draft, World};
use harness::seed::Seeds;
use shared::*;
use std::collections::BTreeSet;
use varve::count::COMPLAINT;
use varve::ext::CAPSULE;
use varve::setup::{COIN, WIDTH, others};
use varve::{Plan, Step, field, log, open};

const VIEWS: usize = 3;

fn world(n: usize) -> World {
    World::new(n, Plan::plain(VIEWS), Seeds::Fixed("rules"))
}

fn span(from: usize, to: usize) -> Vec<u16> {
    (from as u16..=to as u16).collect()
}

/// Joins and dealings, which both branches read alike.
fn dealt(w: &World, one: &mut Branch, two: &mut Branch) -> (Posts, Posts) {
    let joins = filled(&one.round(w, |_| Posts::new()), &two.round(w, |_| Posts::new()));
    let deals = filled(&one.round(w, |_| joins.clone()), &two.round(w, |_| joins.clone()));
    (joins, deals)
}

/// The last f parties are corrupt, and the "copied" ones before them are honest processes that run twice. The second
/// branch has 2f + 1 processes and does not count the dealing of party N. With no copy, f + 1 honest parties stand in
/// it alone, so fewer than T are left to sign the other root, and what two coins show belongs to no fixed table.
fn two_coins_on_one_mask(n: usize, copied: usize) -> String {
    let w = world(n);
    let (s, both) = (&w.setup, w.setup.f + copied);
    let alone = 2 * s.f + 1 - both;
    let mut one = Branch::new(&w, &span(alone + 1, n));
    let mut two = Branch::new(&w, &[span(1, alone), span(n - both + 1, n)].concat());
    let (joins, deals) = dealt(&w, &mut one, &mut two);
    let said = one.round(&w, |_| deals.clone());
    let lacks = |j: u16| j == 1 || j as usize > alone;
    let other = two.round(&w, |j| if lacks(j) { less(&deals, &[n as u16]) } else { deals.clone() });
    let shown = [one.end(&w, filled(&said, &other)), two.end(&w, filled(&other, &said))];
    let tables: Vec<_> = [&one, &two].iter().filter_map(|branch| branch.table(s)).collect();
    let certified = [one.certified(s, &shown[0]), two.certified(s, &shown[1])];
    let (joins, corrupt) = (list(s, &joins), Corrupt(&w, span(n - s.f + 1, n)));
    let read = |u: usize| match &tables[..] {
        [a, b] => two_coins(s, a, u, &b.head.coin, |j| check_in(s, b, u, j)),
        _ => corrupt.points(&tables[0], &joins, u),
    };
    let rows = tables.first().map_or(0, |t| right(&w, t, &joins, read));
    let coins: BTreeSet<_> = tables.iter().map(|t| &t.head.coin).collect();
    let (coins, fixed) = (coins.len(), certified[usize::from(one.posts(Step::Show).is_none())]);
    let seeds = if fixed { rows } else { 0 };
    format!(
        "N = {n}, corrupt {}, copied {copied}: coins of tables {coins}, rows read {rows} of 3, certified table: {}, its seeds read {seeds} of 3",
        s.f,
        yes(fixed)
    )
}

#[test]
fn two_groups_open_two_coins() {
    let play = |n: usize| [0, n - 3 * ((n - 1) / 3) - 1].map(|copied| two_coins_on_one_mask(n, copied));
    let mut got: Vec<_> = [4, 5, 6, 8, 11].into_iter().flat_map(play).collect();
    got.dedup();
    outcome("varve-two-coins", &got);
}

/// The first f parties are corrupt, and the log drops the dealing of party N. The last f parties get the files first
/// and go on as far as they can. Then helper 1 changes its file by the coin as it knows it, and the others get this form.
fn late_file(n: usize) -> String {
    let w = world(n);
    let (s, corrupt) = (&w.setup, Corrupt(&w, span(1, w.setup.f)));
    let mut one = Branch::new(&w, &span(1, s.t));
    let mut early = Branch::new(&w, &[span(1, s.f), span(s.t + 1, n)].concat());
    let (joins, deals) = dealt(&w, &mut one, &mut early);
    let deals = less(&deals, &[n as u16]);
    let said = filled(&one.round(&w, |_| deals.clone()), &early.round(&w, |_| deals.clone()));
    let mut files = filled(&one.round(&w, |_| said.clone()), &early.round(&w, |_| said.clone()));
    let echoes = early.round(&w, |_| files.clone());
    let shown = less(&early.round(&w, |_| echoes.clone()), &corrupt.1);

    let (frame, dealers) = (public(s, &joins), span(1, n - 1));
    let own = |&j: &u16| (j, coin_point(s, &corrupt.shares(&frame, &deals, &dealers, j).unwrap()));
    let points: Vec<_> = corrupt.1.iter().map(own).chain(bodies(&shown)).collect();
    let coin = through(s, &borrowed(&points), COIN, 0);
    let mut file = Draft::of(1, one.sent[&(Step::File as u8)].0, &files[0]);
    let mut values = field::unpack(&file.body[CAPSULE..], s.plan.pairs_len()).unwrap();
    let shift = [1; WIDTH];
    for u in 1..=VIEWS {
        field::add_assign(&mut values[s.plan.pad_at(u)..][..WIDTH], &shift);
        field::sub_assign(&mut values[s.plan.mask_at(u)..][..WIDTH], &field::hankel::<WIDTH>(&coin, &shift));
    }
    file.body = [&file.body[..CAPSULE], &open::packed(&values)].concat();
    files[0] = corrupt.seal(&file);
    let signed = one.end(&w, files);
    let table = one.table(s).unwrap();
    let count = |u| seeds(&w, &table, &list(s, &joins), u).len();
    format!(
        "N = {n}: coin known before the file is fixed: {}, table certified: {}, seeds of views 1 to 3: {:?}",
        yes(coin == table.head.coin),
        yes(one.certified(s, &signed)),
        [1, 2, 3].map(count)
    )
}

#[test]
fn a_file_follows_the_coin() {
    outcome("varve-late-file", &[4, 5, 7, 10].map(late_file));
}

/// All finish a session. Then some honest parties lose their marks and start again in the attempt, on new fresh bytes,
/// beside the f corrupt ones. The log shows the old joins of the others.
fn second_run(n: usize, restarts: usize) -> String {
    let (w, mut again) = (world(n), world(n));
    let s = &w.setup;
    let mut first = Branch::new(&w, &span(1, n));
    let joins = first.round(&w, |_| Posts::new());
    let signed = first.end(&w, joins.clone());
    let table = first.table(s).unwrap();
    assert!(first.certified(s, &signed));
    again.fresh.iter_mut().for_each(|bytes| bytes[0] ^= 1);
    let mut second = Branch::new(&again, &[span(1, restarts), span(n - s.f + 1, n)].concat());
    let rejoined = filled(&second.round(&again, |_| Posts::new()), &joins);
    second.end(&again, rejoined);
    let (joins, corrupt, other) = (list(s, &joins), Corrupt(&w, span(n - s.f + 1, n)), second.table(s));
    let read = |u: usize| match &other {
        Some(b) => two_coins(s, &table, u, &b.head.coin, |j| check_in(s, b, u, j)),
        None => corrupt.points(&table, &joins, u),
    };
    let seeds = right(&w, &table, &joins, read);
    format!(
        "N = {n}, restarts {restarts}: second table: {}, seeds of the first read {seeds} of 3",
        yes(other.is_some())
    )
}

#[test]
fn a_second_run_of_one_attempt() {
    let play = |n: usize| [0, 1].map(|less| second_run(n, n - 2 * ((n - 1) / 3) - less));
    outcome("varve-second-run", &[4, 5, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}

/// A post under the long-term key of a party that fell after its erasure.
fn fallen(w: &World, j: u16, step: Step, context: &[u8; 48], body: &[u8]) -> Vec<u8> {
    log::seal(w.of(j).signing_key(), j, context, step as u8, body, &[], &[0; 32]).unwrap()
}

/// The last f parties are exposed, and dealer 1 lags after its statement. The others finish and erase. Then parties
/// fall up to T - 1 in all, and party 2 complains to dealer 1.
fn late_complaint(n: usize) -> String {
    let w = world(n);
    let (s, exposed) = (&w.setup, Corrupt(&w, span(n - w.setup.f + 1, n)));
    let mut rest = Branch::new(&w, &span(2, n));
    let mut lagging = Branch::new(&w, &[1]);
    let (joins, deals) = dealt(&w, &mut rest, &mut lagging);
    let mut said = filled(&rest.round(&w, |_| deals.clone()), &lagging.round(&w, |_| deals.clone()));
    let signed = rest.end(&w, said.clone());
    let table = rest.table(s).unwrap();
    assert!(rest.live().all(|m| m.erased()) && rest.certified(s, &signed));

    let (frame, joins) = (public(s, &joins), list(s, &joins));
    let mut complaint = Draft::of(2, frame.run, &said[1]).body;
    complaint[0] = COMPLAINT;
    said[1] = fallen(&w, 2, Step::State, &frame.run, &complaint);
    let reply = Draft::of(1, frame.run, &lagging.round(&w, |_| said.clone())[0]);
    let point = |&j: &u16| (j, received(&frame, 1, &deals[0], j, &exposed.seed(j)).unwrap());
    let mut known: Points = exposed.1.iter().map(point).collect();
    if reply.step == Step::Answer as u8 {
        let dealing = Draft::of(1, frame.run, &deals[0]);
        let digests: Vec<_> = dealing.parts.iter().map(|part| log::part_digest(part)).collect();
        let (sums, coins) = (frame.sums(&dealing.body).unwrap(), reply.body[1..33].try_into().unwrap());
        known.insert(2, frame.reopen(1, 2, &digests, &sums, &coins, &reply.body[37..]).unwrap()[0].to_vec());
    }
    let (at, rows): (Vec<_>, Vec<_>) = known.into_iter().unzip();
    let pads = field::through(&at, &rows, s.plan.pairs_len(), 0);
    let held = [span(2, s.t - s.f), exposed.1].concat();
    let read = |u: usize| {
        let mut points = lasting(&w, &held, &table, &joins, u);
        points.insert(1, pads[s.plan.pad_at(u)..][..WIDTH].to_vec());
        points
    };
    let seeds = right(&w, &table, &joins, read);
    let answered = yes(reply.step == Step::Answer as u8);
    format!(
        "N = {n}, exposed {}, corrupt in all {}: answer: {answered}, seeds read {seeds} of 3",
        s.f,
        held.len()
    )
}

/// The first f parties lag, on a branch that does not count the dealing of party N. The others finish and erase. Then
/// T - 2f of them fall, and post a file, an echo and a point of the coin to those who lag.
fn late_echo(n: usize) -> String {
    let w = world(n);
    let (s, exposed) = (&w.setup, span(n - w.setup.f + 1, n));
    let mut rest = Branch::new(&w, &span(s.f + 1, n));
    let mut lagging = Branch::new(&w, &[span(1, s.f), exposed.clone()].concat());
    let (joins, deals) = dealt(&w, &mut rest, &mut lagging);
    let said = rest.round(&w, |_| deals.clone());
    let other = lagging.round(&w, |_| less(&deals, &[n as u16]));
    let signed = rest.end(&w, filled(&said, &other));
    let table = rest.table(s).unwrap();
    assert!(rest.live().all(|m| m.erased()) && rest.certified(s, &signed));

    let late = span(s.f + 1, s.t - s.f);
    let mut posts = filled(&other, &said);
    for step in [Step::File, Step::Echo, Step::Coin, Step::Spread] {
        posts = lagging.round(&w, |_| posts.clone());
        let (Some((context, _)), own) = (lagging.sent.get(&(step as u8)), bodies(&posts)) else { break };
        for &j in late.iter().filter(|_| step != Step::Spread) {
            let point = || open::packed(&through(s, &borrowed(&own), COIN, j));
            let body = if step == Step::Coin { point() } else { own[0].1.clone() };
            posts[j as usize - 1] = fallen(&w, j, step, context, &body);
        }
    }
    let (joins, held) = (list(s, &joins), [late, exposed].concat());
    let dealers = others(n, &[n as u16]);
    let row = WIDTH * (2 * dealers.len() - s.t);
    let second = lagging.posts(Step::Spread).map(|spread| {
        let parts =
            |(j, post): (u16, &Vec<u8>)| (!post.is_empty()).then(|| (j, Draft::of(j, [0; 48], post).parts));
        let coin = through(s, &borrowed(&bodies(lagging.posts(Step::Coin).unwrap())), COIN, 0);
        (coin, opened(s, &(1..).zip(spread).filter_map(parts).collect::<Vec<_>>(), row * VIEWS))
    });
    let read = |u: usize| match &second {
        Some((coin, list)) => {
            let at = |j: u16| row * (u - 1) + WIDTH * (j as usize - 1);
            two_coins(s, &table, u, coin, |j| dealers.contains(&j).then(|| list[at(j)..][..WIDTH].to_vec()))
        }
        None => lasting(&w, &held, &table, &joins, u),
    };
    let seeds = right(&w, &table, &joins, read);
    let coin = yes(second.is_some());
    format!(
        "N = {n}, exposed {}, corrupt in all {}: second coin: {coin}, seeds read {seeds} of 3",
        s.f,
        held.len()
    )
}

#[test]
fn fallen_parties_post_to_those_who_lag() {
    let got = [4, 5, 7, 10].map(|n| {
        [format!("complaint, {}", late_complaint(n)), format!("file, echo and coin, {}", late_echo(n))]
    });
    outcome("varve-fallen-posts", &got.concat());
}
