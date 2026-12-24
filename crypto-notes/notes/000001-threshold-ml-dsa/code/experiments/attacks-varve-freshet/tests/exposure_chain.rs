//! Varve beside stolen lasting keys, forks and views that run again. Members and voters run the calls of the crate. The
//! chain is a model: a block may name an attempt and a root, a vote is a signature of the lasting key on domain, epoch,
//! view, kind and body, and T votes of one kind on one body are a certificate. The plays set the order of all votes.
#[path = "shared/memory.rs"]
mod memory;
#[path = "shared/varve.rs"]
mod shared;

use attacks_varve_freshet::outcome;
use harness::seed::Seeds;
use shared::*;
use std::collections::BTreeMap;
use varve::ext::{self, CAPSULE};
use varve::session::process_seed;
use varve::setup::WIDTH;
use varve::table::{capsules_digest, pair, short_key, tag};
use varve::{Abort, Head, Member, Plan, Setup, Step, Table, certified, count, field, hash, log, named, tree};

const VIEWS: usize = 4;
const SIZES: [usize; 3] = [4, 7, 10];

fn committee(n: usize) -> Committee {
    Committee::new(n, Seeds::Fixed("chain"))
}

/// What a voter tests before it accepts a block that names a root. It takes the attempt alone from the block.
fn accepts(c: &Committee, own: (u8, u64, Plan), attempt: u64, table: &Table, from: &Ran) -> Option<Setup> {
    let s = c.setup(own.0, own.1, attempt, own.2);
    let named = count::names(&s.sid, &table.head.run, &from.joins);
    (certified(&s, &table.root(), &from.proof) && named).then_some(s)
}

/// The thief has read the disks of the first parties once. In later sessions it either listens, or it runs the log
/// and joins first in their names, so that the processes of the owners find other keys on the list and stop. In epoch
/// 2 all have run a first attempt and erased it before the read, and the log has dropped the signatures on its root.
#[test]
fn lasting_keys_open_later_sessions() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let (f, plan) = ((n - 1) / 3, Plan::plain(VIEWS));
        let first = c.setup(1, 2, 1, plan);
        let mut last = Step::Join;
        let ended = session_less(&c, &first, &c.fresh(&c.all(), 0), Some(Step::Show), |step| last = step);
        assert!(ended.is_none() && last == Step::Show);
        for (keys, joins) in [(f + 1, true), (f, true), (f + 1, false)] {
            let mut opened = Vec::new();
            for (epoch, attempt) in [(2, 2), (3, 1), (4, 1)] {
                let s = c.setup(1, epoch, attempt, plan);
                let (held, owners) = (&c.all()[..keys], c.fresh(&c.all(), epoch));
                let mut processes = owners.clone();
                if joins {
                    processes[..keys].iter_mut().for_each(|p| p.1 = [p.0 as u8; 32]);
                }
                let ran = session(&c, &s, &processes, |_| ()).unwrap();
                assert!(accepts(&c, (1, epoch, plan), attempt, &ran.table, &ran).is_some());
                for (j, fresh) in owners[..keys].iter().filter(|_| joins) {
                    let mut owner = Member::at(&s, c.of(*j), *j, fresh).unwrap();
                    owner.round(&s, c.of(*j), &[]).unwrap();
                    let list = log::deliver(&ran.posts[&(Step::Join as u8)], *j);
                    assert_eq!(owner.round(&s, c.of(*j), &list), Err(Abort::Order));
                }
                let own = |&j: &u16| (j, vec![*process_seed(c.of(j), j, &[j as u8; 32], &s.sid).seed()]);
                let (_, claims) = from_processes(&s, &ran, &held.iter().map(own).collect::<Vec<_>>());
                let passive = from_points(&s, &ran.table, |u| points_of(&c, &s, ran.fixed(), held, u));
                opened.push(right(&c, &s, &ran, &claims).max(right(&c, &s, &ran, &passive)));
                memory::release();
            }
            let how = if joins { "joins in their names" } else { "listens" };
            got.push(format!("N = {n}, {keys} disks, {how}: seeds of {VIEWS} in epochs 2, 3, 4: {opened:?}"));
        }
    }
    outcome("varve-lasting-keys", &got);
}

/// Domain, epoch and view.
type At = (u8, u64, u64);
/// A table with its join list, or none in an epoch with no seeds.
type Fixed<'a> = Option<(&'a Table, &'a [u8])>;

const NOTARIZE: u8 = 0;
const NULLIFY: u8 = 1;
const FINALIZE: u8 = 2;

struct Vote {
    j: u16,
    body: Vec<u8>,
    signature: Vec<u8>,
    field: Vec<u8>,
}

fn message(at: At, kind: u8, body: &[u8]) -> Vec<u8> {
    [&[at.0, kind][..], &at.1.to_le_bytes(), &at.2.to_le_bytes(), body].concat()
}

/// The votes of these parties. Notarize and nullify votes carry the field of the view.
fn cast(c: &Committee, s: &Setup, fixed: Fixed, at: At, kind: u8, body: &[u8], parties: &[u16]) -> Vec<Vote> {
    let one = |&j: &u16| Vote {
        j,
        body: body.to_vec(),
        signature: c.of(j).sign(b"vote", &message(at, kind, body), &[0; 32]).unwrap(),
        field: fixed
            .map_or(Vec::new(), |(table, joins)| field_of(s, c.of(j), j, table, joins, at.2).unwrap()),
    };
    parties.iter().map(one).collect()
}

/// One vote of this kind for each party whose signature passes.
fn signed<'a>(s: &Setup, at: At, kind: u8, votes: &'a [Vote]) -> BTreeMap<u16, &'a Vote> {
    let good = |v: &&Vote| s.keys.signed(v.j, b"vote", &message(at, kind, &v.body), &v.signature);
    votes.iter().filter(good).map(|v| (v.j, v)).collect()
}

/// The seed of a certificate, if T votes on this body pass. It is zero where no table is fixed.
fn certificate(s: &Setup, fixed: Fixed, at: At, kind: u8, body: &[u8], votes: &[Vote]) -> Option<Seed> {
    let on = signed(s, at, kind, votes).into_values().filter(|v| v.body == body).take(s.t);
    let (voters, fields): (Vec<_>, Vec<_>) = on.map(|v| (v.j, v.field.clone())).unzip();
    match fixed {
        None => (voters.len() == s.t).then_some([0; 32]),
        Some((t, _)) => Some(t.rows[at.2 as usize - 1].open_seed(s, &t.head, at.2, &voters, &fields)?.0),
    }
}

/// The seed that a reader with the vote keys alone takes from finalize votes, whose body is seed and block. It is zero
/// where T votes name no seed.
fn read(s: &Setup, at: At, block: &[u8], votes: &[Vote]) -> Option<Seed> {
    let on = signed(s, at, FINALIZE, votes).into_values().filter(|v| v.body[32..] == *block);
    let seeds: Vec<Seed> = on.map(|v| v.body[..32].try_into().unwrap()).collect();
    let none = seeds.iter().filter(|seed| **seed == [0; 32]).count() >= s.t;
    named(s, &seeds).or(none.then_some([0; 32]))
}

/// The claim on the seed of a view from the fields in these votes.
fn claim<'a>(s: &Setup, table: &Table, view: u64, votes: impl Iterator<Item = &'a Vote>) -> Seed {
    let point =
        |v: &Vote| (v.j, table.rows[view as usize - 1].check(s, &table.head, view, v.j, &v.field).unwrap());
    let (at, rows): (Vec<_>, Vec<_>) = votes.map(point).take(s.t).unzip();
    seed_of(table, view, &field::through(&at, &rows, WIDTH, 0))
}

/// These parties end epoch 1 on a block that names this root or none, and run view 1 of epoch 2. Each step waits for
/// the certificate of the step before. It gives the seed that a reader takes.
fn two_views(c: &Committee, s: &Setup, parties: &[u16], ran: Option<&Ran>, block: &[u8]) -> Option<Seed> {
    let last = ran.map_or(Vec::new(), |ran| ran.table.root().to_vec());
    let zero = certificate(
        s,
        None,
        (1, 1, 9),
        NOTARIZE,
        &last,
        &cast(c, s, None, (1, 1, 9), NOTARIZE, &last, parties),
    )?;
    let body = [&zero[..], &last].concat();
    read(s, (1, 1, 9), &last, &cast(c, s, None, (1, 1, 9), FINALIZE, &body, parties))?;
    let (at, fixed) = ((1, 2, 1), ran.map(Ran::fixed));
    let seed = certificate(s, fixed, at, NOTARIZE, block, &cast(c, s, fixed, at, NOTARIZE, block, parties))?;
    read(s, at, block, &cast(c, s, None, at, FINALIZE, &[&seed[..], block].concat(), parties))
}

/// The last f parties lag, and miss the session and the block that fixes its table. The first T finalize view 1. The
/// thief then reads keys of some of these, and leads the laggards through a second attempt, or to a last block that
/// names no root.
#[test]
fn keys_read_later_fork_the_parties_that_lag() {
    let mut got = Vec::new();
    for n in [4, 5, 6, 7, 10] {
        let c = committee(n);
        let (plan, all) = (Plan::plain(VIEWS), c.all());
        let s = c.setup(1, 2, 1, plan);
        let (ahead, lag) = all.split_at(s.t);
        let ran = session(&c, &s, &c.fresh(ahead, 0), |_| ()).unwrap();
        let seed = two_views(&c, &s, ahead, Some(&ran), b"block").unwrap();
        for keys in [n - 2 * s.f, n - 2 * s.f - 1] {
            let side = [&ahead[..keys], lag].concat();
            let second = session(&c, &c.setup(1, 2, 2, plan), &c.fresh(&side, 1), |_| ()).and_then(|other| {
                let again = accepts(&c, (1, 2, plan), 2, &other.table, &other)?;
                two_views(&c, &again, &side, Some(&other), b"other")
            });
            let other = second.is_some_and(|x| x != seed);
            let none = two_views(&c, &s, &side, None, b"other") == Some([0; 32]);
            got.push(format!("N = {n}, {keys} keys: a reader takes another seed: {other}, or none: {none}"));
        }
        memory::release();
    }
    outcome("varve-lagging-fork", &got);
}

/// A corrupt party leads each of 64 views. It shows its block to a few honest parties, whose votes the network keeps
/// from all others, and adds the f corrupt fields. If it likes the first bit of its claim on the seed, it completes the
/// notarization. If not, the honest parties time out and nullify.
#[test]
fn corrupt_parties_see_the_seed_first() {
    let mut got = Vec::new();
    for n in [4, 5, 6, 7, 10] {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(64));
        let ran = session(&c, &s, &c.fresh(&c.all(), 0), |_| ()).unwrap();
        let (all, fixed) = (c.all(), Some(ran.fixed()));
        for honest in [n - 2 * s.f, n - 2 * s.f - 1] {
            let (mut seen, mut kept, mut liked) = (0, 0, 0);
            for view in 1..=64 {
                let at = (1, 1, view);
                let mut votes = cast(&c, &s, fixed, at, NOTARIZE, b"block", &all[..s.f + honest]);
                assert!(certificate(&s, fixed, at, NOTARIZE, b"block", &votes[s.f..]).is_none());
                let claim = claim(&s, &ran.table, view, votes.iter());
                let seed = if claim[0] & 1 == 1 {
                    votes.extend(cast(&c, &s, fixed, at, NOTARIZE, b"block", &all[s.f + honest..s.t]));
                    certificate(&s, fixed, at, NOTARIZE, b"block", &votes).unwrap()
                } else {
                    let votes = cast(&c, &s, fixed, at, NULLIFY, b"", &all[s.f..]);
                    certificate(&s, fixed, at, NULLIFY, b"", &votes).unwrap()
                };
                seen += usize::from(claim == seed);
                kept += claim[0] & 1;
                liked += claim[0] & seed[0] & 1;
            }
            got.push(format!(
                "N = {n}, {honest} honest votes: {seen} of 64 seen, {liked} of {kept} blocks have the bit"
            ));
        }
        memory::release();
    }
    outcome("varve-early-sight", &got);
}

/// T votes open one view. From its value anyone claims the seeds of the next eight views.
#[test]
fn an_open_spare_row_shows_its_window() {
    let c = committee(4);
    let s = c.setup(1, 1, 1, Plan { spare: 40, ..Plan::plain(15) });
    let ran = session(&c, &s, &c.fresh(&c.all(), 0), |_| ()).unwrap();
    let voters = &c.all()[..s.t];
    let shown = |view: u64| {
        let rows: Vec<_> = points_of(&c, &s, ran.fixed(), voters, view as usize).into_values().collect();
        let value = field::through(voters, &rows, WIDTH, 0);
        let right =
            |v: &u64| opened(&c, &s, ran.fixed(), *v, voters) == Some(seed_of(&ran.table, *v, &value));
        let later: Vec<_> = (view + 1..view + 9).filter(right).collect();
        format!("15 plain rows, view {view} opens: later views shown {later:?}")
    };
    outcome("varve-spare-rows", &[1, 15, 16, 31, 32, 33, 64, 67].map(shown));
}

/// An epoch has run, and its views run again after a session under a new attempt. A block names the old attempt with
/// its root, and old finalize votes are shown again.
#[test]
fn views_that_run_again() {
    let mut got = Vec::new();
    for n in [4, 7] {
        let c = committee(n);
        let plan = Plan::plain(VIEWS);
        let s = c.setup(1, 2, 1, plan);
        let ran = session(&c, &s, &c.fresh(&c.all(), 0), |_| ()).unwrap();
        let first = &c.all()[..s.t];
        let seen: Vec<_> =
            (1..=VIEWS as u64).map(|u| opened(&c, &s, ran.fixed(), u, first).unwrap()).collect();
        let old = cast(&c, &s, None, (1, 2, 1), FINALIZE, &[&seen[0][..], b"block"].concat(), first);
        let cases = [
            ("no new name", 1, 1),
            ("a new domain", 1, 2),
            ("a new tag", 2, 1),
            ("a new tag and domain", 2, 2),
        ];
        for (what, tag, domain) in cases {
            let fresh = c.setup(tag, 2, 2, plan);
            let new = session(&c, &fresh, &c.fresh(&c.all(), 1), |_| ()).unwrap();
            let (s2, fixed) = match accepts(&c, (tag, 2, plan), 1, &ran.table, &ran) {
                Some(s2) => (s2, &ran),
                None => (fresh, &new),
            };
            let known = right(&c, &s2, fixed, &seen);
            let replayed = read(&s2, (domain, 2, 1), b"block", &old).is_some();
            got.push(format!(
                "N = {n}, {what}: {known} seeds known ahead, an old finalization passes: {replayed}"
            ));
        }
        memory::release();
    }
    outcome("varve-views-again", &got);
}

/// The chain forks after it has fixed the table. In each view some parties vote on one branch and some on the other,
/// each once. A later nullification by the last T parties shows the true seed.
#[test]
fn votes_add_up_over_branches() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 1, 1, Plan::plain(VIEWS));
        let ran = session(&c, &s, &c.fresh(&c.all(), 0), |_| ()).unwrap();
        let (all, fixed) = (c.all(), Some(ran.fixed()));
        for votes in [s.t, s.t - 1] {
            let (one, two) = all[..votes].split_at(votes / 2);
            let opens = |&view: &u64| {
                let at = (1, 1, view);
                let [a, b] =
                    [(b"a", one), (b"b", two)].map(|(x, on)| cast(&c, &s, fixed, at, NOTARIZE, x, on));
                let both: Vec<_> = a.into_iter().chain(b).collect();
                assert!(
                    [b"a", b"b"].iter().all(|x| certificate(&s, fixed, at, NOTARIZE, *x, &both).is_none())
                );
                let later = cast(&c, &s, fixed, at, NULLIFY, b"", &all[s.f..]);
                certificate(&s, fixed, at, NULLIFY, b"", &later)
                    == Some(claim(&s, &ran.table, view, both.iter()))
            };
            let opened = (1..=VIEWS as u64).filter(opens).count();
            got.push(format!("N = {n}, {} and {} votes on two blocks: {opened} seeds", one.len(), two.len()));
        }
        memory::release();
    }
    outcome("varve-branches", &got);
}

/// The first T parties run through all views. Then the last T start again from a snapshot, on other blocks. A voter
/// needs its lasting secret, the table and the join list alone. The snapshot holds the fixed table, or is older than the
/// session, which then runs on fresh bytes or on the same bytes.
#[test]
fn a_relaunch_from_a_snapshot() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let (s, all) = (c.setup(1, 1, 1, Plan::plain(VIEWS)), c.all());
        let [ran, other, twin] = [0, 1, 0].map(|draw| session(&c, &s, &c.fresh(&all, draw), |_| ()).unwrap());
        let run = |ran: &Ran, block: &[u8], parties: &[u16], view| {
            let votes = cast(&c, &s, Some(ran.fixed()), (1, 1, view), NOTARIZE, block, parties);
            certificate(&s, Some(ran.fixed()), (1, 1, view), NOTARIZE, block, &votes).unwrap()
        };
        let older = [("older, on fresh bytes", &other), ("older, on the same bytes", &twin)];
        for (from, again) in [("with the table", &ran)].into_iter().chain(older) {
            let same =
                |&view: &u64| run(&ran, b"a", &all[..s.t], view) == run(again, b"b", &all[s.f..], view);
            got.push(format!("N = {n}, {from}: {} seeds repeat", (1..=VIEWS as u64).filter(same).count()));
        }
        memory::release();
    }
    outcome("varve-relaunch", &got);
}

/// A table under the true run, with the true coin and the true entries of the first T parties. The thief lists the
/// others as late, and makes their capsules and entries itself, on points of its choice.
fn false_table(c: &Committee, s: &Setup, real: &Table) -> Table {
    let all = c.all();
    let (dealers, missing, helpers) = (all[..s.t].to_vec(), all[s.t..].to_vec(), all[..2 * s.f + 1].to_vec());
    let (mut capsules, mut keys) = (Vec::new(), Vec::new());
    for &j in &missing {
        for &h in &helpers {
            let made = ext::encapsulate(&c.listings[j as usize - 1].encapsulation, &[h as u8; 32]).unwrap();
            capsules.extend(&made.0[..CAPSULE]);
            keys.push((j, h, made.1));
        }
    }
    let (sid, run, coin) = (s.sid, real.head.run, real.head.coin.clone());
    let head = Head { sid, run, dealers, missing, helpers, coin, capsules: capsules_digest(&capsules) };
    let leaf = |u: usize| {
        let true_leaf = field::unpack(&real.rows[u - 1].to_bytes(), real.head.leaf_len(s, u)).unwrap();
        let mut values = true_leaf[..WIDTH * s.t].to_vec();
        for (j, h, key) in &keys {
            let both = pair(&run, u, *j, *h, WIDTH, &short_key(&run, u, *j, *h, key));
            values.extend(both[..WIDTH].iter().map(|&x| field::sub(*j, x)));
            values.extend(tag(&head.coin, &both[..WIDTH], &both[WIDTH..]));
        }
        varve::open::packed(&values)
    };
    let leaves: Vec<_> = (1..=s.plan.rows()).map(leaf).collect();
    let digests: Vec<_> = (1..).zip(&leaves).map(|(u, leaf)| hash::leaf(&run, u, leaf)).collect();
    let root = hash::root(&head.to_bytes(), &tree::build(&digests)[1]);
    Table::from_bytes(s, &root, &[head.to_bytes(), capsules, leaves.concat()].concat()).unwrap()
}

/// The first f members are corrupt, and a block of the epoch before names a false table. Corrupt voters make it final,
/// and honest voters test its root. Each member tests the join list before its first field in both cases. The first T
/// parties open the seed of the true table, and a quorum with the last f opens a second one.
#[test]
fn corrupt_voters_of_the_epoch_before() {
    let mut got = Vec::new();
    for n in SIZES {
        let c = committee(n);
        let s = c.setup(1, 2, 1, Plan::plain(VIEWS));
        let ran = session(&c, &s, &c.fresh(&c.all(), 0), |_| ()).unwrap();
        let (forged, all) = (false_table(&c, &s, &ran.table), c.all());
        for (voters, tested) in [("corrupt voters", false), ("honest voters", true)] {
            let refused = tested && accepts(&c, (1, 2, s.plan), 1, &forged, &ran).is_none();
            let fixed = (if refused { &ran.table } else { &forged }, &ran.joins[..]);
            let quorum = [&all[..s.f + 1], &all[s.t..]].concat();
            let seeds = |u| [&all[..s.t], &quorum].map(|q| opened(&c, &s, fixed, u, q).unwrap());
            let two = (1..=VIEWS as u64).filter(|&u| seeds(u)[0] != seeds(u)[1]).count();
            // The thief has its own points, one honest vote, and the points that it chose.
            let points = |u| {
                let mut known = points_of(&c, &s, fixed, &all[..s.f + 1], u);
                known.extend(all[s.t..].iter().map(|&j| (j, vec![j; WIDTH])));
                known
            };
            let claims = from_points(&s, fixed.0, points);
            let early = |k: usize| (1..).zip(&claims).filter(|(u, claim)| seeds(*u)[k] == **claim).count();
            let (first, second) = (early(0), early(1));
            got.push(format!(
                "N = {n}, {voters}: {two} views with two seeds; at one honest vote {first} first and {second} second seeds open"
            ));
        }
        memory::release();
    }
    outcome("varve-corrupt-voters", &got);
}
