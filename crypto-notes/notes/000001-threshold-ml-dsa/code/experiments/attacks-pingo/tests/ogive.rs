//! Attacks on Ogive. The plays read inner values of corrupt parties, and judges those of honest ones, so this file builds
//! the source of the crate as its unit tests do: with the switches of src/switch.rs, all of which keep their rule unless a
//! play names it. It has no test harness, so that the unit tests of the crate do not run again. Keys come from key
//! generation, and pools from the circuit unless a play says that its kits are ideal.
extern crate self as ogive;

#[allow(dead_code, unused_imports, clippy::duplicate_mod, clippy::manual_is_multiple_of)]
#[path = "../../../ogive/src"]
mod inside {
    pub(crate) mod block;
    pub(crate) mod chain;
    pub(crate) mod circuit;
    pub(crate) mod coordinator;
    pub(crate) mod describe;
    pub(crate) mod digits;
    pub(crate) mod ext;
    pub(crate) mod fixed;
    pub(crate) mod frame;
    pub(crate) mod group;
    pub(crate) mod halves;
    pub(crate) mod keeper;
    pub(crate) mod keycheck;
    pub(crate) mod keygen;
    pub(crate) mod lab;
    pub(crate) mod link;
    pub(crate) mod list;
    pub(crate) mod load;
    pub(crate) mod making;
    pub(crate) mod nonce;
    pub(crate) mod pack;
    pub(crate) mod params;
    pub(crate) mod piece;
    pub(crate) mod pool;
    pub(crate) mod prove;
    pub(crate) mod record;
    pub(crate) mod relay;
    pub(crate) mod response;
    pub(crate) mod round;
    pub(crate) mod score;
    pub(crate) mod seen;
    pub(crate) mod session;
    pub(crate) mod sets;
    pub(crate) mod signer;
    pub(crate) mod stage;
    pub(crate) mod switch;
    mod tests;
    pub(crate) mod transcript;
    pub(crate) mod wipe;
    pub(crate) mod wires;
}
#[path = "ogive/duties.rs"]
mod duties;
#[allow(dead_code, clippy::duplicate_mod)]
#[path = "../../../ogive/tests/common/keys.rs"]
mod keys;
#[path = "ogive/pairs.rs"]
mod pairs;
#[path = "ogive/solve.rs"]
mod solve;
#[path = "ogive/three.rs"]
mod three;

use attacks_pingo::{expect, say};
use coordinator::{Coordinator, Opened};
use describe::{describe, identity_key};
use group::Group;
use harness::seed::Seeds;
use inside::*;
use keeper::Keeper;
use keygen::{KeyGen, Keying, Relay};
use list::{Asked, read_list};
use making::{Made, Making};
use params::{Form, HALF_Z, P, Row};
use pool::Pool;
use record::group;
use relay::PoolRelay;
use seen::Seen;
use session::{Next, Plan, Session};
use signer::Signer;

type Party = u16;
type Parties = u16;
type Digest = [u8; 64];
type Key = [u8; 32];
type Name = [u8; 16];

/// The refusals of src/lib.rs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Abort {
    Malformed,
    Coordinator,
    Party(Party),
    Nobody,
    Refused,
    KeyCheck,
}

/// The key of number run on one description: the first of its runs that passes the key check.
fn generated(form: Form, row: u8, t: u8, n: usize, run: u64) -> keys::World {
    let (seeds, team) = (Seeds::Fixed("attacks on ogive"), if form == Form::Three { 0 } else { 3 });
    let (own, description) = keys::described(form, row, t, n, team, seeds);
    let meter = &mut harness::Meter::new(n);
    let data =
        (0..64).find_map(|x| keys::run(meter, &own, &description, seeds, 64 * run + x).unwrap()).unwrap();
    let group = group(&description, &data).unwrap();
    keys::World { description, data, group, signers: Vec::new(), seeds: own }
}

impl keys::World {
    /// A new process of party i + 1.
    fn process(&self, i: usize) -> Keeper {
        Keeper::new(Signer::recover(&self.seeds[i], &self.description, &self.data).unwrap())
    }

    /// A coordinator for a set.
    fn coordinator(&self, set: Parties) -> Coordinator {
        Coordinator::new(group(&self.description, &self.data).unwrap(), set).unwrap()
    }

    /// The judge's value: the piece that party i + 1 lacks, among three of three or two pairs.
    fn lacked(&self, i: usize) -> [[i32; 256]; 11] {
        let (own, n) = (self.process(i), self.seeds.len());
        let other = (0..n)
            .map(|l| self.process(l))
            .find(|k| k.s.held.iter().any(|u| !own.s.held.contains(u)))
            .unwrap();
        let x = &other.s.pieces[other.s.held.iter().position(|u| !own.s.held.contains(u)).unwrap()];
        std::array::from_fn(|l| if l < 5 { x.one()[l] } else { x.two()[l - 5] })
    }
}

/// What the coordinator saw while a pool was made: the first request, then requests and replies by round and place.
struct Tape {
    first: Vec<u8>,
    asked: Vec<Vec<Vec<u8>>>,
    said: Vec<Vec<Vec<u8>>>,
}

/// Makes a pool on these fresh bytes, and has all processes keep it.
fn toss(c: &mut Coordinator, ks: &mut [Keeper], counts: (u16, u16), fresh: &[[u8; 96]]) -> (Name, Tape) {
    let (mut relay, first) = PoolRelay::begin(&c.g, c.set, counts.0, counts.1).unwrap();
    let start = |(k, r): (&Keeper, _)| k.s.toss(&first, r).unwrap();
    let (mut runs, mut replies): (Vec<Making>, Vec<_>) = ks.iter().zip(fresh).map(start).unzip();
    let (mut asked, mut said) = (Vec::new(), Vec::new());
    while !relay.finished() {
        let requests = relay.round(&replies).unwrap();
        said.push(std::mem::take(&mut replies));
        for (i, m) in std::mem::take(&mut runs).into_iter().enumerate() {
            match m.step(&ks[i].s, &requests[i]).unwrap() {
                Made::Round(m, x) => (runs.push(*m), replies.push(x)).0,
                Made::Kept(pool) => ks[i].keep(*pool).unwrap(),
            }
        }
        asked.push(requests);
    }
    (c.keep(relay.seen().unwrap()).unwrap(), Tape { first, asked, said })
}

/// One block. It gives the requests of Commit, Open and Take.
fn stock(
    c: &mut Coordinator,
    ks: &mut [Keeper],
    pool: &Name,
    count: usize,
) -> (Vec<u8>, Vec<Vec<u8>>, Vec<u8>) {
    let (b, commit) = c.commit(pool, count).unwrap();
    let r: Vec<_> = ks.iter_mut().map(|k| k.commit(&commit).unwrap()).collect();
    let (b, open) = b.committed(c, &r).unwrap();
    let r: Vec<_> = ks.iter_mut().zip(&open).map(|(k, x)| k.open(x).unwrap()).collect();
    let take = b.opened(c, &r).unwrap();
    ks.iter_mut().for_each(|k| k.take(&take).unwrap());
    (commit, open, take)
}

/// The fresh bytes of party i at a numbered toss.
fn fresh(label: &str, i: usize, toss: u64) -> [u8; 96] {
    harness::seed::fixed(&format!("{label}/{i}"), toss)
}

/// A List request under a pool, with its digest d1 and mu, from public values.
fn listing(
    c: &Coordinator,
    pool: &Name,
    approvers: Parties,
    at: &[Opened],
    msg: &[u8],
) -> (Vec<u8>, Digest, Digest) {
    let (mut pools, mut named) = (vec![*pool], vec![at.len() as u8]);
    for x in at {
        if !pools.contains(&x.pool) {
            pools.push(x.pool);
        }
        named.extend([pools.iter().position(|p| *p == x.pool).unwrap() as u8, x.j as u8, (x.j >> 8) as u8]);
    }
    let head =
        [&pool[..], &c.set.to_le_bytes(), &approvers.to_le_bytes(), &[0, pools.len() as u8 - 1]].concat();
    let ask = [&head[..], &pools[1..].concat(), &named, &[0], msg].concat();
    let mu = rime::parts::message_hash(&c.g.tr, b"", msg).unwrap();
    let (pid, contents) = (c.pools[c.pool(pool).unwrap()].seen.pid, Vec::from_iter(at.iter().map(|x| x.ct)));
    let d1 = list::digest(&c.g, &pid, &list::read_list(&ask).unwrap(), &mu, &contents);
    (ask, d1, mu)
}

/// 1,280 values modulo p' as integers.
fn lifted(z: &[u32]) -> [[i32; 256]; 5] {
    assert_eq!(z.len(), 2 * HALF_Z);
    let centre = |v: u32| if v > P / 2 { v as i32 - P as i32 } else { v as i32 };
    std::array::from_fn(|l| std::array::from_fn(|i| centre(z[256 * l + i])))
}

/// The s with z - z' = (c - c') s, if it is short.
fn quotient(
    x: &([i32; 256], [[i32; 256]; 5]),
    y: &([i32; 256], [[i32; 256]; 5]),
) -> Option<[mldsa::Poly; 5]> {
    let lift = mldsa::ring::lifted;
    attacks_pingo::from_responses(
        &x.1.each_ref().map(lift),
        &lift(&x.0),
        &y.1.each_ref().map(lift),
        &lift(&y.0),
    )
}

/// Whether the first parts of the pieces of a corrupt party and of the piece that it lacks give a forgery.
fn forges_with(k: &Keeper, lacked: &[mldsa::Poly; 5]) -> bool {
    let mut s1 = *lacked;
    for x in &k.s.pieces {
        (0..5).for_each(|l| mldsa::ring::add_assign(&mut s1[l], &mldsa::ring::lifted(&x.one()[l])));
    }
    attacks_pingo::forges(&k.s.g.pk, &s1)
}

/// A release, with the opened image of its attempt: w, the challenge and the summed response.
type Release = (Vec<mldsa::Poly>, ([i32; 256], [[i32; 256]; 5]));

/// What releases under the first key show on the matrix B of the second. With r = w - B z, the judge tests r + c u for
/// u = B s1, and anyone tests c' r - c r' on two releases.
fn foreign(keys: &[keys::World; 2], apart: (usize, usize), foreign: &[Release], own: &[Release]) {
    use mldsa::ring::{add_assign, centre, lifted, multiply, sub_assign};
    let image = |x: &[[i32; 256]]| {
        let mut out = [[0; 256]; 6];
        keys[1].group.a.times(&Vec::from_iter(x.iter().map(lifted)), &mut out);
        out
    };
    let mut s1 = keys[0].lacked(0);
    keys[0]
        .process(0)
        .s
        .pieces
        .iter()
        .for_each(|x| (0..1280).for_each(|p| s1[p / 256][p % 256] += x.one()[p / 256][p % 256]));
    let u = image(&s1[..5]);
    let size =
        |x: &[mldsa::Poly]| attacks_pingo::fit::rms(x.as_flattened().iter().map(|&v| f64::from(centre(v))));
    let sizes = |all: &[Release]| {
        let rest = |x: &Release| {
            let (mut r, bz) = (x.0.clone(), image(&x.1.1));
            (0..6).for_each(|l| sub_assign(&mut r[l], &bz[l]));
            (lifted(&x.1.0), r)
        };
        let all = Vec::from_iter(all.iter().map(rest));
        let judged = all.iter().map(|(c, r)| {
            let mut r = r.clone();
            (0..6).for_each(|l| add_assign(&mut r[l], &multiply(c, &u[l])));
            size(&r)
        });
        let across = all.windows(2).map(|x| {
            let one = |l: usize| {
                attacks_pingo::minus(&multiply(&x[1].0, &x[0].1[l]), &multiply(&x[0].0, &x[1].1[l]))
            };
            size(&[0, 1, 2, 3, 4, 5].map(one))
        });
        let ends =
            |x: Vec<f64>| [x.iter().copied().fold(f64::MAX, f64::min), x.iter().copied().fold(0.0, f64::max)];
        (ends(judged.collect()), ends(across.collect()))
    };
    let (([_, a], [_, b]), ([c, _], [d, _])) = (sizes(foreign), sizes(own));
    say!("r = w - B z and u = B s1, for the matrix B of the other key");
    say!(
        "stocks joined: {} releases, r + c u has rms at most {a:.0}, and c' r - c r' at most {b:.0}",
        foreign.len()
    );
    say!("control, own attempts: {} releases, at least {c:.0} and {d:.0}", own.len());
    say!("control, one keeper for each key: {} lists open, {} releases", apart.1, apart.0);
    expect(foreign.len() > 2 && a < 3e4 && b < 3e5 && c > 2e6 && d > 2e6 && apart == (0, 0));
}

/// The name of a play, whether it is short, its setting and its code.
type Play = (&'static str, bool, &'static str, fn());

fn main() {
    let plays: [Play; 27] = [
        ("labels", true, "three signers, rows 1 and 2", three::labels),
        ("called_place", true, "three signers, row 1", three::called_place),
        ("tables", true, "three signers, row 1", three::tables),
        ("stage_behind_a_pass", true, "three signers, row 1", three::stage_behind_a_pass),
        ("marks_by_index", true, "three signers, row 1", three::marks_by_index),
        ("restart_three", true, "three signers, row 1", three::restart),
        ("one_copied_holder", true, "three signers, row 1", three::one_copied_holder),
        ("foreign_pool_three", true, "three signers, row 1", three::foreign_pool),
        ("replays", true, "three signers", three::replays),
        (
            "repeated_toss",
            false,
            "three signers, row 7, a source that is stuck at one party",
            three::repeated_toss,
        ),
        ("hedged_replays", true, "three signers, row 7, a stuck source under a hedge", three::hedged_replays),
        ("hedged_toss", false, "three signers, row 7, a stuck source under a hedge", three::hedged_toss),
        ("skipped_kits", false, "three signers, row 7, ideal kits", three::skipped_kits),
        ("restart_pairs", true, "two pairs, row 13", pairs::restart),
        ("copied_pair", true, "two pairs, row 13", pairs::copied_pair),
        ("rejected_call", true, "two pairs, row 13", pairs::rejected_call),
        ("foreign_pool_pairs", true, "two pairs, row 13", pairs::foreign_pool),
        ("flags_read", true, "two pairs, row 13, 3 of 4", pairs::flags),
        ("flags_to_key", false, "two pairs, row 15, 3 of 4", pairs::flags_to_key),
        ("copied_fill", true, "two pairs with slots, row 13, 3 of 4", duties::copied_fill),
        ("slot_length", true, "two pairs with slots, row 13, 3 of 4", duties::slot_length),
        ("two_hold_the_key", true, "rows 1, 3 and 13", duties::two_hold_the_key),
        ("approvals", true, "three signers, row 1, 2 of 3", duties::approvals),
        ("foreseen_toss", true, "three signers, row 1", duties::foreseen_toss),
        ("ended_runs", false, "three signers, row 1", duties::ended_runs),
        ("spoiled", true, "rows 1 and 13", duties::spoiled),
        ("leaning", false, "three signers, row 1", duties::leaning),
    ];
    let words: Vec<String> = std::env::args().skip(1).collect();
    let filters: Vec<&String> = words.iter().filter(|w| !w.starts_with('-')).collect();
    let long = words.iter().any(|w| w == "--include-ignored");
    if words.iter().any(|w| w == "--list") {
        return;
    }
    for (name, short, setting, play) in plays {
        if (short || long) && (filters.is_empty() || filters.iter().any(|f| name.contains(f.as_str()))) {
            say!("== {name}: {setting}");
            play();
        }
    }
}
