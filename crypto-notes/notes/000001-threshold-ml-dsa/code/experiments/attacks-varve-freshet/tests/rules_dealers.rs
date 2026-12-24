//! Varve: a copied dealing, a step under another identity and a second build. Honest members run
//! the calls of the crate, but for the parts that a play names. The adversary runs the log and f members.
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;

use attacks_varve_freshet::outcome;
use common::{Calm, Draft, World, keys, prepare, value};
use harness::{Meter, seed::Seeds};
use shared::*;
use varve::count::GOOD;
use varve::deal::ROWS;
use varve::setup::{COIN, WIDTH, others};
use varve::table::short_key;
use varve::{Plan, Setup, Step, Table, field, hash, log, open};

fn world(n: usize, plan: Plan) -> World {
    World::new(n, plan, Seeds::Fixed("rules"))
}

/// At T = 2f + 1 the weights of the parties a = f and b = f + 1 at 0 cancel. Party b posts the parts of a as its own,
/// with the random sums carried to its own nodes. The log hides this post from honest members whose part cannot fit:
/// a, who has none, and at f = 1 also 2f + 1, whose point b would stream, which leaves two goods of T = 3. From f = 2
/// on, party 2f + 1 is corrupt.
fn copied_dealing(n: usize) -> String {
    let w = world(n, Plan::plain(1));
    let (s, f) = (&w.setup, w.setup.f as u16);
    let (a, b, odd) = (f, f + 1, 2 * f + 1);
    let corrupt = Corrupt(&w, [b, odd].into_iter().chain(1..).take(s.f).collect());
    let (mut honest, mut cheats) = (Branch::new(&w, &others(n, &corrupt.1)), Branch::new(&w, &corrupt.1));
    let joins = filled(&honest.round(&w, |_| Posts::new()), &cheats.round(&w, |_| Posts::new()));
    let mut deals = filled(&honest.round(&w, |_| joins.clone()), &cheats.round(&w, |_| joins.clone()));
    let (frame, all) = (public(s, &joins), others(n, &[]));

    let from = Draft::of(a, frame.run, &deals[a as usize - 1]);
    let nodes = |i: u16| [0].into_iter().chain(i + 1..=i + f).collect::<Vec<_>>();
    let sums = frame.sums(&from.body).unwrap();
    let carried: Vec<_> = nodes(b).iter().flat_map(|&x| field::through(&nodes(a), &sums, ROWS, x)).collect();
    deals[b as usize - 1] = corrupt.post(b, Step::Deal, frame.run, open::packed(&carried), from.parts);
    let mut posts = honest.round(&w, |j| if j == a || j == odd { less(&deals, &[b]) } else { deals.clone() });
    let good = |(j, post): (u16, &Vec<u8>)| {
        let d = Draft::of(j, frame.run, post);
        [&[GOOD][..], &log::id_of(&frame.run, j, d.step, &d.body, &d.parts)].concat()
    };
    let statement: Vec<u8> = (1..).zip(&deals).flat_map(good).collect();
    for &j in &corrupt.1 {
        posts[j as usize - 1] = corrupt.post(j, Step::State, frame.run, statement.clone(), Vec::new());
    }

    // If the copy counts, the log leaves out those who lack it, and the cheaters go on with their points of a in the
    // place of b. If not, the cheaters fall silent.
    let (said, mut blind) = (posts.clone(), honest.split(&[a, odd]));
    posts = honest.round(&w, |_| said.clone());
    if honest.posts(Step::Answer).is_some() {
        posts = honest.round(&w, |_| posts.clone());
    }
    let counted = honest.posts(Step::File).is_none();
    for &j in corrupt.1.iter().filter(|_| counted) {
        posts[j as usize - 1] =
            corrupt.post(j, Step::Echo, honest.sent[&(Step::Echo as u8)].0, vec![], vec![]);
    }
    if !counted {
        posts = filled(&posts, &blind.round(&w, |_| said.clone()));
        honest.members.append(&mut blind.members);
    }
    let as_dealt: Vec<u16> = all.iter().map(|&d| if d == b { a } else { d }).collect();
    let shares = |j: u16| corrupt.shares(&frame, &deals, &as_dealt, j).unwrap();
    while honest.live().any(|m| m.table().is_none()) {
        let read = posts.clone();
        posts = honest.round(&w, |_| read.clone());
        let (step, context) = honest.live().next().unwrap().posted();
        for &j in corrupt.1.iter().filter(|_| counted) {
            let post = |body, parts| corrupt.post(j, step.unwrap(), context, body, parts);
            posts[j as usize - 1] = match step.unwrap() {
                Step::Coin => post(coin_point(s, &shares(j)), Vec::new()),
                Step::Spread => {
                    let coin = through(s, &borrowed(&bodies(&read)), COIN, 0);
                    post(Vec::new(), slices(s, &all, &all, &shares(j), &coin))
                }
                Step::Gather => {
                    let part = |(i, p): (u16, &Vec<u8>)| {
                        (i, Draft::of(i, context, p).parts.get(j as usize - 1).cloned())
                    };
                    let some = (1..).zip(&read).filter(|(_, p)| !p.is_empty());
                    let parts: Vec<_> = some.map(part).filter_map(|(i, p)| Some((i, p?))).collect();
                    let width = open::columns(s.f, WIDTH * (2 * n - s.t));
                    post(open::packed(&through(s, &borrowed(&parts), width, 0)), Vec::new())
                }
                _ => post(honest.table(s).unwrap().root().to_vec(), Vec::new()),
            };
        }
    }
    let (table, joins) = (honest.table(s).unwrap(), list(s, &joins));
    assert!(honest.certified(s, &posts));

    let base = &table.head.dealers[..s.t];
    let claims = |shown: &Points| {
        let mut points = corrupt.points(&table, &joins, 1);
        points.extend(shown.clone());
        let mut cancelled: Points = base.iter().map(|&j| (j, vec![0; WIDTH])).collect();
        cancelled.extend(points.clone().into_iter().filter(|(j, _)| base.contains(j) && *j != a && *j != b));
        vec![claim(s, &table, 1, &points), claim(s, &table, 1, &cancelled)]
    };
    let voters: Vec<u16> = others(n, &[&corrupt.1[..], &[a]].concat());
    let needed = votes_needed(&w, &table, &joins, &voters, claims);
    let counts = yes(table.head.dealers.contains(&b));
    format!("N = {n}: the copy counts: {counts}, honest votes until the adversary has the seed: {needed}")
}

#[test]
fn a_dealer_copies_a_dealing() {
    outcome("varve-copied-dealing", &[4, 7, 10, 13].map(copied_dealing));
}

/// The hosts of the first parties call the step of dealing with the identity of the corrupt party N. After a refusal
/// they call it again with their own.
fn other_identity(n: usize, slips: usize) -> String {
    let w = world(n, Plan::plain(1));
    let s = &w.setup;
    let (mut all, corrupt) = (Branch::new(&w, &others(n, &[])), Corrupt(&w, others(n, &others(s.t, &[]))));
    let joins = all.round(&w, |_| Posts::new());
    let mut slipped = all.split(&others(slips, &[]));
    let mut deals = all.round(&w, |_| joins.clone());
    let mut refused = 0;
    for (j, m) in &mut slipped.members {
        let (m, incoming) = (m.as_mut().unwrap(), log::deliver(&joins, *j));
        let reply = m.round(s, w.of(n as u16), &incoming);
        refused += usize::from(reply.is_err());
        deals[*j as usize - 1] = reply.or_else(|_| m.round(s, w.of(*j), &incoming)).unwrap();
    }
    all.members.extend(slipped.members);
    let signed = all.end(&w, deals);
    let (table, joins) = (all.table(s).unwrap(), list(s, &joins));
    assert!(all.certified(s, &signed));
    let own = hash::own(&w.seeds.get("secret", n - 1, 0));
    let claims = |shown: &Points| {
        let read = |j| table.rows[0].check(s, &table.head, 1, j, &short_key(&table.head.run, 1, j, 0, &own));
        let mut points = corrupt.points(&table, &joins, 1);
        points.extend((1..=slips as u16).filter_map(|j| Some((j, read(j)?))).chain(shown.clone()));
        vec![claim(s, &table, 1, &points)]
    };
    let voters: Vec<u16> = (1..=s.t as u16).rev().collect();
    let needed = votes_needed(&w, &table, &joins, &voters, claims);
    format!(
        "N = {n}, slips {slips}, refused {refused}: honest votes until the adversary has the seed: {needed}"
    )
}

#[test]
fn a_step_under_another_identity() {
    let got = [(4, 1), (5, 1), (7, 1), (7, 2), (10, 3)].map(|(n, slips)| other_identity(n, slips));
    outcome("varve-other-identity", &got);
}

/// How the second build differs.
#[derive(Clone, Copy, PartialEq)]
enum Build {
    Same,
    Changed,
    /// Changed, with new labels and a new session. Another name of the session stands for both, since each hash that
    /// gives a pad, a stream, a coin or a signed digest reads this name or one that follows from it.
    Renamed,
}

impl std::fmt::Display for Build {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(["same build", "changed build", "changed build under new labels"][*self as usize])
    }
}

fn renamed(w: &World) -> World {
    let mut other = world(w.setup.n, w.setup.plan);
    other.setup = Setup::new(&[9; 32], w.setup.plan, &w.listings).unwrap();
    other
}

/// Honest member 1 runs a build whose step 8 (a) reads the coin from its other end. This step is written out here.
/// Under new labels it reads no join of the others, and stops there.
fn other_step(n: usize, build: Build) -> String {
    let w = world(n, Plan::plain(3));
    let (s, own) = (&w.setup, if build == Build::Renamed { renamed(&w) } else { world(n, w.setup.plan) });
    let (mut rest, mut one) = (Branch::new(&w, &others(n, &[1])), Branch::new(&own, &[1]));
    let (corrupt, host, all) =
        (Corrupt(&w, others(n, &others(s.t, &[]))), Corrupt(&own, vec![1]), others(n, &[]));
    let turned = |coin: &[u16]| coin.iter().rev().copied().collect::<Vec<_>>();
    let (mut posts, mut seen) = (Posts::new(), None);
    while rest.live().any(|m| m.table().is_none()) {
        let read = posts.clone();
        posts = filled(&rest.round(&w, |_| read.clone()), &one.round(&own, |_| read.clone()));
        if let Some((Some(Step::Spread), context)) = one.live().next().map(|m| m.posted()) {
            let of = |step| filled(rest.posts(step).unwrap(), one.posts(step).unwrap());
            let (frame, deals) = (public(s, &of(Step::Join)), of(Step::Deal));
            let (points, coin) = (
                host.shares(&frame, &deals, &all, 1).unwrap(),
                through(s, &borrowed(&bodies(&read)), COIN, 0),
            );
            assert!(slices(s, &all, &all, &points, &coin) == Draft::of(1, context, &posts[0]).parts);
            if build == Build::Changed {
                let parts = slices(s, &all, &all, &points, &turned(&coin));
                posts[0] = host.post(1, Step::Spread, context, Vec::new(), parts);
            }
            seen = Some((frame, deals, Draft::of(1, context, &posts[0]).parts));
        }
    }
    let table = rest.table(s).unwrap();
    assert!(rest.certified(s, &posts));
    let joins = rest.live().last().unwrap().joins().unwrap().to_vec();
    let (coin, row) = (turned(&table.head.coin), WIDTH * (2 * n - s.t));
    let second = seen.map(|(frame, deals, parts)| {
        let mine =
            |&j: &u16| (j, slices(s, &all, &all, &corrupt.shares(&frame, &deals, &all, j).unwrap(), &coin));
        opened(s, &corrupt.1.iter().map(mine).chain([(1, parts)]).collect::<Vec<_>>(), 3 * row)
    });
    let read = |u: usize| match &second {
        Some(list) => {
            let at = |j: u16| row * (u - 1) + WIDTH * (j as usize - 1);
            two_coins(s, &table, u, &coin, |j| Some(list[at(j)..][..WIDTH].to_vec()))
        }
        None => corrupt.points(&table, &joins, u),
    };
    format!("step, N = {n}, {build}: seeds read {} of 3", right(&w, &table, &joins, read))
}

/// A session of all parties, with its join list.
fn calm(w: &World) -> (Table, Vec<u8>) {
    let mut all = Branch::new(w, &others(w.setup.n, &[]));
    let joins = all.round(w, |_| Posts::new());
    all.end(w, joins.clone());
    (all.table(&w.setup).unwrap(), list(&w.setup, &joins))
}

/// The views 1 to 10 open on their own rows. Then all move to a build in which two views share each spare row from the
/// first on. A voter on this build shows the field of the row that its map gives, and the seed hashes the view.
fn other_map(n: usize, build: Build) -> String {
    let w = world(n, Plan { spare: 16, ..Plan::plain(2) });
    let (s, (table, joins)) = (&w.setup, calm(&w));
    let value = |w: &World, table: &Table, joins: &[u8], row: u64| {
        let (at, points): (Vec<u16>, Vec<_>) =
            (1..=s.t as u16).map(|j| (j, point_of(w, table, joins, j, row).unwrap())).unzip();
        field::through(&at, &points, WIDTH, 0)
    };
    let seen: Vec<_> = (1..=10).map(|row| value(&w, &table, &joins, row)).collect();
    let later = if build == Build::Renamed { renamed(&w) } else { world(n, s.plan) };
    let (table, joins) = if build == Build::Renamed { calm(&later) } else { (table, joins) };
    let map = |view: u64| if build == Build::Same { view } else { 3 + (view - 3) / 2 };
    let known = |&view: &u64| {
        let old = &seen[map(view).min(10) as usize - 1];
        seed_of(&table, view, old) == seed_of(&table, view, &value(&later, &table, &joins, map(view)))
    };
    format!(
        "map, N = {n}, {build}: seeds of the views 11 to 18 known ahead: {}",
        (11..=18).filter(known).count()
    )
}

/// The views 1 and 2 have keys, and a message is sealed to the second. Then all move to a build in which each view reads the next row,
/// and vote on view 1.
fn other_keyed_row(n: usize, build: Build) -> String {
    let w = world(n, Plan { views: 2, spare: 0, first: 1, every: 1, count: 2, timely: true });
    let (table, carries) = prepare(&w, &[]);
    let made = keys(&mut Meter::new(n), &w, &table, carries, &mut Calm).unwrap().0;
    let key = made.keys[1].as_ref().unwrap();
    let sealed = key.seal(&w.setup, b"label", &[7; 32], 1, &[9; 32]).unwrap();
    let later = if build == Build::Renamed { renamed(&w) } else { w };
    let table = if build == Build::Renamed { prepare(&later, &[]).0 } else { table };
    let shown = value(&later, &table, if build == Build::Same { 1 } else { 2 }, &others(later.setup.t, &[]));
    let read = || key.open(&key.released(&shown)?)?.unseal(b"label", &sealed);
    format!("key, N = {n}, {build}: the message is read in view 1: {}", yes(read() == Some([7; 32])))
}

#[test]
fn a_build_that_differs() {
    let builds = [Build::Changed, Build::Same, Build::Renamed];
    let play = |n| [other_step, other_map, other_keyed_row].map(|one| builds.map(|b| one(n, b))).concat();
    outcome("varve-other-build", &[4, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}
