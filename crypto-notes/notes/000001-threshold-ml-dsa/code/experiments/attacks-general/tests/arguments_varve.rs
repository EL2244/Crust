//! Varve: one call under the set-up of another epoch.
//!
//! Parties 1 to f are corrupt, and the log shows each party what the adversary likes. The host of an honest member, or
//! of a reader, holds the set-ups of two epochs and passes the wrong one in one call.
//! The variant arguments-varve-member drops the test of the session's name in the steps of a member, and
//! arguments-varve-reader in `check`, `open` and `open_seed`. The call `named` has no such test, and the README
//! gives this duty to its caller. All steps, keys and signatures are those of the crate.
#[path = "../../../varve/tests/common/mod.rs"]
mod common;

use attacks_general::report;
use common::{Calm, Draft, SMALL, World, field_of, run, small};
use harness::seed::fixed;
use varve::session::process_seed;
use varve::setup::{COIN, WIDTH, set_bytes};
use varve::table::{short_key, tag};
use varve::wire::CAPSULE;
use varve::{Abort, Identity, Member, Setup, Step, Table, certified, ext, field, hash, log, named};

/// Processes that are shown the same posts. A process that refuses a call is dropped, as the README asks.
struct Side(Vec<(u16, Member)>, Vec<(u16, Abort)>);

impl Side {
    fn new(world: &World, parties: impl Iterator<Item = u16>) -> Side {
        let start = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
        Side(parties.map(|j| (j, start(j))).collect(), Vec::new())
    }

    /// One call of each process, under the set-up that its host passes.
    fn round<'a>(
        &mut self,
        world: &World,
        given: impl Fn(u16) -> &'a Setup,
        posts: &[Vec<u8>],
    ) -> Vec<Vec<u8>> {
        let mut out = vec![Vec::new(); world.setup.n];
        self.0.retain_mut(|(j, member)| {
            let post = member.round(given(*j), world.of(*j), &log::deliver(posts, *j));
            post.map(|post| out[*j as usize - 1] = post).map_err(|why| self.1.push((*j, why))).is_ok()
        });
        out
    }

    /// How the calls of party j ended.
    fn call(&self, j: u16) -> String {
        let refused = self.1.iter().find(|refused| refused.0 == j);
        refused.map_or("passes".into(), |refused| format!("is refused ({:?})", refused.1))
    }

    fn step(&self) -> Option<Step> {
        self.0[0].1.posted().0
    }

    /// True rounds up to the certified table, as the last process holds it.
    fn table(mut self, world: &World, mut posts: Vec<Vec<u8>>) -> Table {
        while self.step() != Some(Step::Show) {
            posts = self.round(world, |_| &world.setup, &posts);
        }
        let (j, mut last) = self.0.pop().unwrap();
        world.lists.lock().unwrap().push(last.joins().unwrap().to_vec());
        let done = last.finish(&world.setup, &log::deliver(&posts, j)).unwrap();
        assert!(certified(&world.setup, &done.table.root(), &done.proof));
        done.table
    }
}

/// The seed of view 1 that these votes open for a reader with the true set-up.
fn seed(world: &World, table: &Table, votes: &[(u16, Vec<u8>)]) -> Option<[u8; 32]> {
    let (voters, fields): (Vec<_>, Vec<_>) = votes.iter().cloned().unzip();
    Some(table.rows[0].open_seed(&world.setup, &table.head, 1, &voters, &fields)?.0)
}

fn votes(world: &World, table: &Table, voters: impl Iterator<Item = u16>) -> Vec<(u16, Vec<u8>)> {
    voters.map(|j| (j, field_of(world, table, j, 1).unwrap())).collect()
}

/// The set-up of an earlier epoch with four parties. It lists party f + 1 at the same place, beside three others.
fn smaller(world: &World) -> Setup {
    let other =
        |j: u64| Identity::new(&fixed("earlier epoch", j), &fixed("earlier epoch", 10 + j)).unwrap().1;
    let mut listings: Vec<_> = (1..=4).map(other).collect();
    listings[world.setup.f] = world.listings[world.setup.f].clone();
    Setup::new(&fixed("earlier epoch", 0), SMALL, &listings).unwrap()
}

/// Party N is late. The log runs party f + 1 ahead, beside processes of the corrupt parties. In the call after its
/// echo it gets the smaller set-up, counts three echoes as enough and shows its point of the coin. Helper 1 then
/// shows all others a second file for party N, in which the offset of row 1 moves and the mask moves against it.
fn two_seeds(n: u16, slip: bool) -> (bool, String) {
    let world = small(n as usize);
    let (setup, plan, f) = (&world.setup, world.setup.plan, world.setup.f as u16);
    let (other, ahead) = (smaller(&world), f + 1);
    let mut first = Side::new(&world, 1..=ahead);
    let mut rest = Side::new(&world, (1..n).filter(|&j| j != ahead));
    let mut posts = vec![Vec::new(); n as usize];
    while rest.step() != Some(Step::File) {
        let mut own = first.round(&world, |_| setup, &posts);
        posts = rest.round(&world, |_| setup, &posts);
        posts[f as usize] = own.swap_remove(f as usize);
    }
    let echoes = first.round(&world, |_| setup, &posts);
    // The corrupt processes need no quorum to read their own points.
    let mut lax = small(n as usize).setup;
    lax.t = 1;
    let given = |j| match (j == ahead, slip) {
        (false, _) => &lax,
        (true, true) => &other,
        (true, false) => setup,
    };
    let shown = first.round(&world, given, &echoes);
    let point = |post: &Vec<u8>| match post.is_empty() {
        true => vec![0; COIN],
        false => field::unpack(&Draft::of(0, [0; 48], post).body, COIN).unwrap(),
    };
    let points: Vec<_> = shown[..ahead as usize].iter().map(point).collect();
    let coin = field::through(&(1..=ahead).collect::<Vec<_>>(), &points, COIN, 0);
    let mut file = Draft::of(1, rest.0[0].1.posted().1, &posts[0]);
    let mut values = field::unpack(&file.body[CAPSULE..], plan.pairs_len()).unwrap();
    field::add_assign(&mut values[plan.pad_at(1)..][..WIDTH], &[1; WIDTH]);
    field::sub_assign(&mut values[plan.mask_at(1)..][..WIDTH], &tag(&coin, &[1; WIDTH], &[0; WIDTH]));
    file.body.truncate(CAPSULE);
    field::pack(&values, &mut file.body);
    posts[0] = file.seal(&world);
    let table = rest.table(&world, posts);
    let quorum = |last: u16| (1..n - 1).filter(|&j| j != ahead).take(setup.t - 1).chain([last]);
    let seeds = [n - 1, n].map(|last| seed(&world, &table, &votes(&world, &table, quorum(last))).unwrap());
    let (call, count) = (first.call(ahead), if seeds[0] == seeds[1] { "one seed" } else { "two seeds" });
    (seeds[0] != seeds[1], format!("the call {call}, and two quorums open {count} on the certified table"))
}

#[test]
fn a_member_counts_echoes_under_a_smaller_committee() {
    for n in [7, 10] {
        let (gained, figures) = two_seeds(n, true);
        report(
            &format!("Varve, N = {n}, the coin step under an earlier epoch's set-up"),
            gained,
            false,
            &figures,
        );
        let (gained, figures) = two_seeds(n, false);
        report(&format!("Varve, N = {n}, the coin step under the own set-up"), gained, false, &figures);
    }
}

/// The last f - 1 parties are late. The committee of another epoch has keys of the adversary at their places, and
/// newcomers at the places 2 to f. Party f + 1 gets this set-up in the call that makes its file.
fn late_fields(n: u16, slip: bool) -> (bool, String) {
    let world = small(n as usize);
    let (setup, f) = (&world.setup, world.setup.f as u16);
    let (slips, late) = (f + 1, n - f + 2..=n);
    let secret = |j: u16| fixed::<64>("another epoch", j as u64);
    let mut listings = world.listings.clone();
    for j in (2..=f).chain(late.clone()) {
        listings[j as usize - 1] =
            Identity::new(&fixed("another epoch", 200 + j as u64), &secret(j)).unwrap().1;
    }
    let other = Setup::new(&fixed("another epoch", 0), SMALL, &listings).unwrap();
    let mut side = Side::new(&world, 1..*late.start());
    let mut posts = vec![Vec::new(); n as usize];
    while side.step() != Some(Step::State) {
        posts = side.round(&world, |_| setup, &posts);
    }
    posts = side.round(&world, |j| if slip && j == slips { &other } else { setup }, &posts);
    let call = side.call(slips);
    let table = side.table(&world, posts);
    let head = &table.head;
    // The keys of the corrupt helpers follow from their seeds, and that of the next helper from its capsule.
    let formed = |j: u16, u: usize| {
        let helpers = &head.helpers[..slips as usize];
        let mut out = set_bytes(helpers).to_vec();
        for (place, &h) in helpers.iter().enumerate() {
            let key = if h <= f {
                let seed = process_seed(world.of(h), h, &world.fresh[h as usize - 1], &setup.sid);
                let to = &world.listings[j as usize - 1].encapsulation;
                ext::encapsulate(to, &seed.under(&head.run).key(5, j)).unwrap().1
            } else {
                let at = (j - late.start()) as usize * head.helpers.len() + place;
                let capsule = &table.capsules[CAPSULE * at..][..CAPSULE];
                ext::decapsulate(&ext::kem_expanded(&hash::kem_seed(&secret(j))), capsule).unwrap()
            };
            out.extend(short_key(&head.run, u, j, h, &key));
        }
        out
    };
    let mut right = 0;
    for row in &table.rows {
        for j in late.clone() {
            let point = |field: &[u8]| row.check(setup, head, row.u as u64, j, field);
            let due = point(&field_of(&world, &table, j, row.u).unwrap()).unwrap();
            right += usize::from(point(&formed(j, row.u)) == Some(due));
        }
    }
    let honest = setup.t - 2 * f as usize + 1;
    let mut early = votes(&world, &table, 1..=f + honest as u16);
    early.extend(late.clone().map(|j| (j, formed(j, 1))));
    let due = seed(&world, &table, &votes(&world, &table, 1..=setup.t as u16)).unwrap();
    let opens = seed(&world, &table, &early) == Some(due);
    let all = table.rows.len() * late.len();
    let word = if opens { "opens" } else { "does not open" };
    let figures = format!(
        "the call {call}, {right} of {all} points of late honest parties are read, and the seed of a view {word} on \
         {honest} honest votes, where {} are due",
        setup.t - f as usize
    );
    (right == all && opens, figures)
}

#[test]
fn a_member_seals_its_file_under_the_keys_of_another_committee() {
    for n in [7, 10] {
        let (gained, figures) = late_fields(n, true);
        report(
            &format!("Varve, N = {n}, the file step under another epoch's set-up"),
            gained,
            false,
            &figures,
        );
        let (gained, figures) = late_fields(n, false);
        report(&format!("Varve, N = {n}, the file step under the own set-up"), gained, false, &figures);
    }
}

/// A reader holds head and row of the true table, and is shown the fields of the three corrupt parties of ten.
#[test]
fn a_reader_opens_a_row_under_a_smaller_committee() {
    let world = small(10);
    let table = run(&world, &[], &mut Calm).remove(0).unwrap().table;
    let (voters, fields): (Vec<_>, Vec<_>) = votes(&world, &table, 1..=3).into_iter().unzip();
    let due = seed(&world, &table, &votes(&world, &table, 4..=10)).unwrap();
    for (name, given) in [("an earlier epoch's", &smaller(&world)), ("the own", &world.setup)] {
        let read = table.rows[0].open_seed(given, &table.head, 1, &voters, &fields).map(|opened| opened.0);
        let gained = read.is_some_and(|seed| seed != due);
        let figures = match read {
            Some(_) if gained => "the reader takes a false seed on no honest vote",
            Some(_) => "the reader takes the true seed",
            None => "the call is refused",
        };
        report(&format!("Varve, N = 10, open_seed under {name} set-up"), gained, false, figures);
    }
}

/// The three corrupt parties of ten name a seed of their choice in their finalize votes. The crate does not build these
/// votes, so the play passes the three values as if their signatures had passed.
#[test]
fn signed_seeds_are_counted_under_a_smaller_committee() {
    let world = small(10);
    for (name, given, due) in
        [("an earlier epoch's", &smaller(&world), true), ("the own", &world.setup, false)]
    {
        let gained = named(given, &[[9; 32]; 3]) == Some([9; 32]);
        let figures = if gained { "three values of the adversary name its seed" } else { "no seed is named" };
        report(&format!("Varve, N = 10, named under {name} set-up"), gained, due, figures);
    }
}
