//! A second run for the check of secrets (CT_EXAMPLE=ct_refused bash ct.sh glaze-joined), on the paths that refuse. Deals
//! and loads fail on false keys, sessions on the lattice engine end or stall on false replies, and in each form and at
//! both levels a signer refuses false requests and zero bytes. The plain form takes a pool by kinds. Then signers meet
//! a pool under a changed key, and pools on squares meet false squares and take all three crosses.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/two.rs"]
mod two;

use common::bound;
use common::keys::Listed;
use common::run::{self, Counts, Fail, SMALL};
use glaze::dealer::Member;
use glaze::key::Rest;
use glaze_joined::bound::coordinator::Trunk;
use glaze_joined::bound::pool::{CUT, Party, dealt};
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, TOSSED};
use glaze_joined::keys::{self, Dealing, Entry, Group, Key, Load};
use glaze_joined::listing::FOUR;
use glaze_joined::pool::{Family, Pool, Request};
use glaze_joined::sign::Abort as Refusal;
use glaze_joined::wire::{HEAD, LINK};
use harness::meter::{Meter, Phase, Silence};
use harness::seed::Seeds;
use moulin_core::field::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::error::Abort;
use moulin_mpc::wire::{Vector, read_into, write_values};
use std::sync::Arc;

const SEEDS: Seeds = Seeds::Fixed("glaze-joined/ct-refused");

/// The step after the message, the byte that changes in the request to signer 1 (from the end if under zero), and the
/// refusal of that signer.
type Lie = (usize, isize, &'static str);
const H: isize = HEAD as isize;
const L: isize = LINK as isize;

/// A false digest at Reveal; a false score in the call; the own link, the other link and the proof at Answer.
const ON_PLAIN: &[Lie] = &[
    (0, H, "Coordinator"),
    (2, -2, "Coordinator"),
    (3, H + L, "Coordinator"),
    (3, H, "Nobody"),
    (3, -99, "Proof"),
];
/// A false score at Fix; the own string and the other link at Call; a secret at Open; the proof at Answer.
const ON_TOSSED: &[Lie] =
    &[(2, -2, "Coordinator"), (3, -1, "Coordinator"), (3, H, "Nobody"), (4, H, "Nobody"), (5, -99, "Proof")];
/// The own commitment at Reveal; the gates at Score, Prove and Answer; a false score and a false proof behind true gates.
const ON_BOUND: &[Lie] = &[
    (0, H + 64, "Coordinator"),
    (1, H, "Gates"),
    (2, H, "Gates"),
    (2, -2, "Coordinator"),
    (3, H, "Gates"),
    (3, -99, "Proof"),
];
/// The gates at Prove, and the salt of the radius, which follows gates, links, a length and one node of the path.
const ON_LATE: &[Lie] = &[(2, H, "Gates"), (3, H + 32 + 2 * L + 2 + 48, "Proof")];
/// At 228 bits, a false score and a false proof, and the salt of the radius behind a node of 64 bytes.
const ON_WIDE: &[Lie] = &[(2, -2, "Coordinator"), (3, -99, "Proof")];
const ON_WIDE_LATE: &[Lie] = &[(3, H + 32 + 2 * L + 2 + 64, "Proof")];

fn main() {
    false_keys();
    for (kind, lies) in [(PLAIN, ON_PLAIN), (TOSSED, ON_TOSSED), (BOUND, ON_BOUND), (LATE, ON_LATE)] {
        false_requests(Form { kind, level: 192 }, lies);
    }
    for (kind, lies) in [(PLAIN, ON_WIDE), (BOUND, ON_WIDE), (LATE, ON_WIDE_LATE)] {
        false_requests(Form { kind, level: 228 }, lies);
    }
    changed_keys();
    false_squares();
    crossed();
    println!("each false key, reply and request was refused, and a pool with crosses is ready");
}

fn copy(e: &Entry) -> Entry {
    Entry {
        set: e.set.clone(),
        share: e.share.clone(),
        rest: e.rest.clone(),
        kappa: e.kappa.clone(),
        pairs: e.pairs.clone(),
        digest: e.digest.clone(),
        ..*e
    }
}

/// Loads and deals that fail, all but one on secret values.
fn false_keys() {
    let (list, public, entries) = two::dealt(Form::PLAIN, SEEDS);
    let name = glaze::session::key_name(&public);
    let changed = |change: fn(&mut Entry)| {
        let mut e = copy(&entries[2]);
        change(&mut e);
        e
    };
    assert!(keys::load(&name, &list, changed(|_| ())).is_ok());
    assert_eq!(keys::load(&name, &list, changed(|e| e.share[0][0] ^= 1)).err(), Some(Load::Damaged));
    assert_eq!(keys::load(&name, &list, changed(|e| e.scale = 2)).err(), Some(Load::Unlisted));
    // A share that is not the rest, equal keys, another kappa, a long rest and a short one.
    let faults: [fn(&mut Entry); 5] = [
        |e| e.share[0][0] ^= 1,
        |e| e.pairs[2] = e.pairs[4],
        |e| e.kappa[5] ^= 1,
        |e| e.share.iter_mut().chain(&mut e.rest).flatten().for_each(|x| *x = x.wrapping_mul(3)),
        |e| e.share.iter_mut().chain(&mut e.rest).flatten().for_each(|x| *x >>= 2),
    ];
    assert!(keys::checked(&name, &list, changed(|_| ())).is_ok());
    for fault in faults {
        assert_eq!(keys::checked(&name, &list, changed(fault)).err(), Some(Load::Faulty));
    }
    assert_eq!(keys::deal(&list, &ct::secret([0; 32])).err(), Some(Dealing::Unsupported));
    let deal = |change: fn(&mut [Member])| {
        let member = |e: &Entry| Member {
            id: e.id,
            share: e.share.clone(),
            rest: e.rest.clone(),
            scale: e.scale,
            pairs: e.pairs.clone(),
        };
        let mut members = Vec::from_iter(entries.iter().map(member));
        change(&mut members);
        keys::entries(&list, SMALL, &public, None, &members).err()
    };
    // A false sum, keys of a pair that differ, and a true sum over two long rests.
    assert_eq!(deal(|m| (m[1].share[0][0], m[1].rest[0][0]) = (99, 99)), Some(Dealing::Unsupported));
    assert_eq!(deal(|m| m[1].pairs[3][0] ^= 1), Some(Dealing::Unsupported));
    let long = deal(|m| {
        for (i, step) in [(3, 9), (4, -9)] {
            let (share, rest) = (&mut m[i].share[9], &mut m[i].rest[9]);
            share.iter_mut().chain(rest).for_each(|x| *x = x.wrapping_add(step));
        }
    });
    assert!(matches!(long, Some(Dealing::Check(_))), "{long:?}");
    // At 7 of 10 a key toward a party outside the set repeats another one.
    let mut key = Listed::passing(&[201], 3, 1);
    for m in key.members[0].iter_mut() {
        m.share.iter_mut().chain(&mut m.rest).for_each(|p| *p = ct::secret(*p));
        m.pairs.iter_mut().for_each(|k| *k = ct::secret(*k));
    }
    assert!(key.entries(201).is_ok());
    key.members[0][0].pairs[8] = key.members[0][1].pairs[9];
    assert!(key.entries(201).is_err());
}

/// Changes one byte of the message to signer 1 at this step of the phase.
fn lie(meter: &mut Meter, phase: Phase, step: usize, at: isize) {
    meter.tamper(move |hop, mut message| {
        if (hop.phase, hop.step, hop.party, hop.from_party) == (phase, step, 1, false) {
            let at = at.rem_euclid(message.len() as isize) as usize;
            message[at] ^= 1;
        }
        Some(message)
    });
}

/// Blocks of two attempts under a window that holds each sum, one block for each false request.
fn false_requests(form: Form, lies: &[Lie]) {
    let (mut group, keys) = two::two(form, SEEDS);
    group.row.core.per_block = 2;
    (group.follows.score.level, group.follows.score.window) = (0, glaze::params::P as i64);
    // The gated forms and the wide level take a short chain and the small table.
    if !form.bare() || form.level == 228 {
        (group.row.core.chain, group.row.comb) = (4, 64);
    }
    let family = if form.tossed() { Family::Tree } else { Family::Kinds };
    let (request, mut crs, mut meter) =
        (Request::of(&group, &[0, 1], lies.len(), family), Crs::new(), Meter::new(2));
    request.expand(&mut crs).expect("within the caps");
    meter.begin(Phase::Offline);
    let (group, mut next) = (Arc::new(group), 0);
    let task = Pool::<Lattice>::coordinator(&request).expect("a task").1;
    let refused = |end: Result<Vec<u8>, Fail>, why: &str| {
        assert!(matches!(&end, Err(Fail::Party(1, said)) if said.contains(why)), "{end:?} in place of {why}");
    };
    if form.bare() {
        let made = common::pool::session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0);
        let (ready, pool) = made.expect("a pool");
        if form == Form::TOSSED {
            false_replies(&crs, &keys, &request, meter.of(Phase::Offline).rounds as usize - 6);
        }
        let zero = Pool::<Lattice>::party(&crs, &keys[0], &request, &task, 1, &ct::secret([0; 64]));
        assert_eq!(zero.err(), Some(Abort::Draw));
        let mut signers = run::signers(&group, keys, ready);
        let (head, zero) = (commit_request(&pool, 0), ct::secret([0; 32]));
        let s = &mut signers[1];
        let third = if form.tossed() { s.fix(&head, &zero) } else { s.prove(&head, &zero) };
        assert_eq!(
            [s.commit(&head, &zero).err(), s.score(&head, &zero).err(), third.err()],
            [Some(Refusal::Bytes); 3]
        );
        for &(step, at, why) in lies {
            lie(&mut meter, Phase::Online, step, at);
            let counts = &mut Counts::default();
            refused(run::sign(&mut meter, &group, &mut signers, &pool, &mut next, b"m", SEEDS, counts), why);
        }
    } else {
        let made = bound::session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0);
        let (ready, pool) = made.expect("a pool");
        match (form.kind, form.level) {
            (BOUND, 192) => false_gates(&crs, &keys, &request),
            (LATE, 192) => long_on_the_grid(&group, &keys[0]),
            _ => {}
        }
        let zero = Party::<Lattice>::open(&keys[0], &request, &task, &bound::BUILD, 1, &ct::secret([0; 64]));
        assert_eq!(zero.err(), Some(Abort::Draw));
        let mut signers = bound::signers(&group, keys, ready);
        let zero = signers[1].commit(&commit_request(&pool.plain, 0), &ct::secret([0; 32]));
        assert_eq!(zero, Err(Refusal::Bytes));
        for &(step, at, why) in lies {
            lie(&mut meter, Phase::Online, step, at);
            let counts = &mut Counts::default();
            refused(
                bound::sign(&mut meter, &group, &mut signers, &pool, &mut next, b"m", SEEDS, counts),
                why,
            );
        }
    }
}

/// Sessions that end on a false secret of the toss, a false proof on a key block, and a false link at both signers,
/// which the final check finds.
fn false_replies(crs: &Crs, keys: &[Key], request: &Request, link: usize) {
    let links = LINK * request.setting().quartets();
    for (at, from, byte, why) in [
        (link - 1, 1, 0, Abort::Opening),
        (link, 1, links + FOUR + 9_000, Abort::Opening),
        (link, 0, 12, Abort::Openings),
    ] {
        let mut change = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            replies[from..].iter_mut().filter(|_| round == at).for_each(|r| r[byte] ^= 1);
        };
        let mut meter = Meter::new(2);
        meter.begin(Phase::Offline);
        let end = common::pool::changed::<Lattice>(&mut meter, crs, keys, request, SEEDS, 1, &mut change);
        assert!(matches!(end, Err((_, _, Silence::Aborted(said))) if said == why), "{why:?}");
    }
}

/// Sessions of the bound form that stall on false gates in the first and the second round, and on a false digest of the
/// own part.
fn false_gates(crs: &Crs, keys: &[Key], request: &Request) {
    for (step, at, why) in [(2, 0, Abort::Echo), (3, CUT + 64, Abort::OwnEntry), (4, 0, Abort::Echo)] {
        let mut meter = Meter::new(2);
        meter.begin(Phase::Offline);
        lie(&mut meter, Phase::Offline, step, at as isize);
        let end = bound::session::<Lattice>(&mut meter, crs, keys, request, SEEDS, 1);
        assert!(matches!(end, Err((1, _, Silence::Aborted(said))) if said == why), "{why:?}");
    }
}

/// The check on the grid refuses a long rest.
fn long_on_the_grid(group: &Group, key: &Key) {
    let long = |p: &[i64; 256]| p.map(|x| x.wrapping_mul(3));
    let rest = Rest { x: key.tested.rest.x.iter().map(long).collect(), scale: 64 };
    assert!(keys::tested(&group.row, rest).is_err());
}

/// A group of two signers on a short chain, with blocks of two attempts that all pass, and a request for one block.
fn short(form: Form, family: Family) -> (Arc<Group>, Vec<Key>, Request, Crs) {
    let (mut group, keys) = two::two(form, SEEDS);
    (group.row.core.chain, group.row.core.per_block, group.row.comb) = (4, 2, 64);
    (group.follows.score.level, group.follows.score.window) = (0, glaze::params::P as i64);
    let (request, mut crs) = (Request::of(&group, &[0, 1], 1, family), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    (Arc::new(group), keys, request, crs)
}

/// The kappa of signer 1 changes after its pool. A long one fails at Score, and another one makes the witness false.
/// In the bound form the signer refuses a pool on dealt coins, and a party refuses to start.
fn changed_keys() {
    let long = |k: &mut Key| k.tested.kappa.iter_mut().for_each(|x| *x = x.wrapping_mul(2));
    let other = |k: &mut Key| k.tested.kappa[0] = k.tested.kappa[0].wrapping_sub(1);
    type Change = fn(&mut Key);
    let plays: [(Form, Change, u64); 3] =
        [(Form::PLAIN, long, 0), (Form::PLAIN, other, 1), (Form::TOSSED, other, 1)];
    for (form, change, calls) in plays {
        let (group, mut keys, request, crs) = short(form, Family::Squares);
        let (mut meter, mut counts) = (Meter::new(2), Counts::default());
        meter.begin(Phase::Offline);
        let made = common::pool::session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0);
        let (ready, pool) = made.expect("a pool");
        change(&mut keys[1]);
        let mut signers = run::signers(&group, keys, ready);
        let end = run::sign(&mut meter, &group, &mut signers, &pool, &mut 0, b"m", SEEDS, &mut counts);
        assert!(matches!(&end, Err(Fail::Party(1, said)) if said.contains("Nobody")), "{end:?}");
        assert_eq!(counts.calls, calls);
    }
    let (group, mut keys, request, crs) = short(Form { kind: BOUND, level: 192 }, Family::Kinds);
    let mut ready = dealt(&group, &keys, 1, &[1; 32], &|_| {}).expect("a pool").0;
    let (mut trunk, task) = Trunk::<Lattice>::new(&request).expect("a task");
    let open = |i: usize| {
        Party::<Lattice>::open(&keys[i], &request, &task, &bound::BUILD, 1, &SEEDS.get("pool", i, 1))
            .expect("a start")
    };
    let (mut parties, strings): (Vec<_>, Vec<_>) = (0..2).map(open).unzip();
    strings.iter().for_each(|s| ct::open_slice(s));
    let list = trunk.strings(&strings).expect("a list");
    let gates = Vec::from_iter(parties.iter_mut().map(|p| p.take(&list).expect("gates")));
    gates.iter().for_each(|g| ct::open_slice(g));
    let sums = trunk.gates(&gates).expect("sums");
    other(&mut keys[1]);
    assert_eq!(parties[1].start(&crs, &keys[1], &sums[1]).err(), Some(Abort::Task));
    let mut signer = glaze_joined::bound::sign::Signer::new(group, keys.remove(1));
    assert_eq!(signer.take(ready.remove(1)), Err(Refusal::Key));
}

/// An opened square with no root ends the session at once, and one times four ends it at the final check.
fn false_squares() {
    let (_, keys, request, crs) = short(Form::PLAIN, Family::Squares);
    let none = (2..).map(Fp::from_i64).find(|x| x.inverse_root().is_none()).expect("a value");
    for (by, why) in [(none, Abort::OpenedValue), (Fp::from_i64(4), Abort::Openings)] {
        // Four coins have ten sources each, and round 3 opens their squares.
        let mut change = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            for reply in replies.iter_mut().filter(|_| round == 3) {
                let (len, mut squares) = (Vector::values(40).len(), Vec::<Fp>::new());
                read_into(&reply[..len], &mut squares);
                squares[7] = squares[7] * by;
                reply[..len].copy_from_slice(&write_values(&squares[..40]));
            }
        };
        let mut meter = Meter::new(2);
        meter.begin(Phase::Offline);
        let end = common::pool::changed::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0, &mut change);
        assert!(matches!(end, Err((_, _, Silence::Aborted(said))) if said == why), "{why:?}");
    }
}

/// The smallest pool on squares whose chain, low bits and high bits all take products from pairs of ciphertexts.
fn crossed() {
    let (mut group, keys) = two::two(Form::PLAIN, SEEDS);
    (group.row.core.chain, group.row.core.per_block, group.row.comb) = (23, 760, 64);
    let shape = glaze_joined::slots::choose(190, 23, 64, 2, false).expect("a shape");
    assert_eq!(shape.cross, [1, 1, 1]);
    let (request, mut crs) = (Request::of(&group, &[0, 1], 1, Family::Squares), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let mut meter = Meter::new(2);
    meter.begin(Phase::Offline);
    common::pool::session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool");
}
