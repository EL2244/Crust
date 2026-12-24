//! The pool's session: its values, its bytes, and each check beside a twin that passes. Most runs take the engine that
//! hides nothing. The final check on the links runs on the lattice engine.
#[allow(dead_code)]
mod common;
use common::pool::{Stop, changed, split, sum};
use glaze_joined::gates::comb;
use glaze_joined::keys::{Group, Key};
use glaze_joined::listing::{FOUR, Lister, Shares, link, pad};
use glaze_joined::pool::{Pool, Public, Ready, Request, View, dealt};
use glaze_joined::toss;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase, Silence};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Lattice, Plain};
use moulin_mpc::error::Abort;
use moulin_mpc::session::Step;

const TIED: usize = FOUR + glaze_joined::form::NARROW.key_proof();
const SECRET: usize = 32;
const SEEDS: Seeds = Seeds::Fixed("glaze-joined/pool");
/// With a chain of 4 and 128 points the program has five rounds, after four rounds of the engine.
const LIST: usize = 9;
const TOSS: usize = 10;
const LINK: usize = 11;

type Ran = Result<(Vec<Box<Ready>>, Public), Stop>;

fn run<E: Engine + Send>(
    (group, keys): &(Group, Vec<Key>),
    blocks: usize,
    number: u64,
    change: common::pool::Change,
) -> (Ran, Meter) {
    let (request, mut crs) = (Request::new(group, &keys[0].set, blocks), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let mut meter = Meter::new(group.row.core.n);
    meter.begin(Phase::Offline);
    (changed::<E>(&mut meter, &crs, keys, &request, SEEDS, number, change), meter)
}

fn views(ready: &[Box<Ready>]) -> Vec<View> {
    ready.iter().map(|r| r.view()).collect()
}

/// Whether each link is mu + lambda' E on the sums of the shares, and the sum of the shares that were sent.
fn links_hold(views: &[View]) -> bool {
    let lambda = toss::lambda(&views[0].toss);
    (0..views[0].links.len()).all(|g| {
        let e = Vec::from_iter((4 * g..4 * g + 4).map(|k| sum(views, |v| v.e[k])));
        let due = link(&e, &core::array::from_fn(|j| sum(views, |v| v.mu[g][j])), &lambda);
        let sent: [Fp; 4] = core::array::from_fn(|j| sum(views, |v| v.own_links[g][j]));
        sent == due && views.iter().all(|v| v.links[g] == due && v.toss == views[0].toss)
    })
}

fn near(count: usize, of: usize, p: f64) -> bool {
    (count as f64 - of as f64 * p).abs() <= 5.0 * (of as f64 * p * (1.0 - p)).sqrt() + 1.0
}

#[test]
fn values_have_their_form_and_links_are_true() {
    for (chain, points) in [(3, 128), (6, 64)] {
        let key = common::pool::cut(&[0, 2, 3], 3, chain, 341, points);
        let (ready, public) = run::<Plain>(&key, 3, 0, &mut |_, _, _| ()).0.expect("a pool");
        assert!(ready.iter().all(|r| r.public() == public));
        let mut views = views(&ready);
        assert!(links_hold(&views) && views[0].e.len() == 1024);
        let (far, table) = (key.0.follows.far, comb(points.ilog2() as usize));
        let (mut ks, mut js) = (vec![0; chain + 1], vec![0f64; points]);
        for k in 0..1024 {
            let e = sum(&views, |v| v.e[k]).to_u64();
            let (steps, j) = split(e, chain, far, table).expect("E has one of its two forms");
            assert!(split(e + 1, chain, far, table).is_none());
            ks[steps] += 1;
            js[j] += 1.0;
        }
        for i in 0..=chain {
            let p = 0.5f64.powi((i + 1).min(chain) as i32);
            assert!(near(ks[i], 1024, p) && (i > 3 || !near(0, 1024, p)), "K = {i} of {chain}: {}", ks[i]);
        }
        let mean = 1024.0 / points as f64;
        let chi = |js: &[f64]| js.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>();
        let halved = Vec::from_iter((0..points).map(|j| if j % 2 == 0 { 0.0 } else { js[j] + js[j - 1] }));
        assert!(chi(&js) < 220.0 && chi(&halved) > 220.0);
        views[1].e[5] += Fp::ONE;
        assert!(!links_hold(&views), "the control");
    }
}

#[test]
fn a_dealer_of_coins_gives_the_same_form() {
    let (group, keys) = common::pool::cut(&[0, 1], 2, 4, 3, 64);
    let (ready, _) = dealt(&group, &keys, 2, &[1; 32], &|e| e[3] = Fp::new(77)).expect("a pool");
    let views = views(&ready);
    assert!(links_hold(&views) && sum(&views, |v| v.e[3]) == Fp::new(77));
    assert!(split(sum(&views, |v| v.e[2]).to_u64(), 4, group.follows.far, comb(6)).is_some());
}

fn stopped(ran: Ran) -> (usize, Abort) {
    match ran.err() {
        Some((_, round, Silence::Aborted(why))) => (round, why),
        _ => panic!("the pool is ready"),
    }
}

#[test]
fn the_final_check_weighs_the_links() {
    let key = common::pool::cut(&[0, 1], 2, 4, 2, 128);
    let (ran, meter) = run::<Lattice>(&key, 3, 0, &mut |_, _, _| ());
    assert!(links_hold(&views(&ran.expect("the twin").0)));
    assert_eq!(meter.of(Phase::Offline).rounds, LINK as u64 + 6);
    // All signers get one false link, or one false value in the program's last round.
    for at in [LINK, LIST - 1] {
        let mut change = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            replies.iter_mut().filter(|_| round == at).for_each(|r| r[12] ^= 1);
        };
        assert_eq!(stopped(run::<Lattice>(&key, 3, 0, &mut change).0).1, Abort::Openings);
    }
}

#[test]
fn each_false_reply_ends_the_pool() {
    // Three sign under a threshold of two, so place 1 verifies place 0 alone.
    let key = common::pool::cut(&[1, 2, 4], 2, 4, 2, 128);
    let (entry, links) = (48 * 3 + 64, 22);
    let flip = |at: usize, places: &'static [usize], byte: usize| {
        let mut change = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            places.iter().filter(|_| round == at).for_each(|&p| replies[p][byte] ^= 1);
        };
        stopped(run::<Plain>(&key, 2, 0, &mut change).0)
    };
    let (ran, meter) = run::<Plain>(&key, 2, 0, &mut |round, sent, replies| {
        let due =
            [(LIST, entry, 3 * entry), (TOSS, SECRET, 3 * SECRET), (LINK, links + TIED, links + 3 * TIED)];
        assert!(due.iter().all(|d| d.0 != round || (sent[0].len(), replies[0].len()) == (d.1, d.2)));
    });
    assert!(ran.is_ok() && meter.of(Phase::Offline).rounds == LINK as u64 + 6);
    // The own entry, secret or tie is not the one sent.
    assert_eq!(flip(LIST, &[1], entry), (LIST, Abort::OwnEntry));
    assert_eq!(flip(TOSS, &[1], SECRET), (TOSS, Abort::OwnEntry));
    assert_eq!(flip(LINK, &[1], links + TIED), (LINK, Abort::OwnEntry));
    // A secret misses its commitment.
    assert_eq!(flip(TOSS, &[1], 0), (TOSS, Abort::Opening));
    assert_eq!(flip(LIST, &[1], entry - 1), (TOSS, Abort::Opening));
    // A list that one signer alone holds gives another toss, under which true proofs fail.
    assert_eq!(flip(LIST, &[1], 0), (LINK, Abort::Opening));
    assert_eq!(flip(LIST, &[1], 2 * entry), (LINK, Abort::Opening));
    // A false tie, proof or padding of a member that the signer verifies.
    for byte in [0, FOUR, FOUR + 9_000, TIED - 1] {
        assert_eq!(flip(LINK, &[1], links + byte), (LINK, Abort::Opening));
    }
    let mut twice = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        let padding = links + TIED - 2..links + TIED;
        replies[1]
            .iter_mut()
            .take(padding.end)
            .skip(padding.start)
            .filter(|_| round == LINK)
            .for_each(|x| *x ^= 1);
    };
    assert_eq!(stopped(run::<Plain>(&key, 2, 0, &mut twice).0), (LINK, Abort::Opening));
    // What a signer does not verify, and a link that one signer alone holds, meet the echo of toss 2.
    assert_eq!(flip(LINK, &[1], links + 2 * TIED + FOUR), (LINK + 1, Abort::Echo));
    assert_eq!(flip(LINK, &[1], 0), (LINK + 1, Abort::Echo));
    // A second list of secrets in place of the links.
    let mut kept = Vec::new();
    let mut again = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| match round {
        TOSS => kept = replies[0].clone(),
        LINK => replies[0] = kept.clone(),
        _ => (),
    };
    assert_eq!(stopped(run::<Plain>(&key, 2, 0, &mut again).0), (LINK, Abort::Form));
}

#[test]
fn each_of_the_t_less_one_key_proofs_must_hold() {
    // Three sign under a threshold of three, so place 1 verifies place 0 first and then place 2.
    let key = common::pool::cut(&[1, 2, 4], 3, 4, 2, 128);
    assert!(run::<Plain>(&key, 2, 0, &mut |_, _, _| ()).0.is_ok());
    for byte in [0, FOUR + 9_000, 2 * TIED, 2 * TIED + FOUR + 9_000] {
        let mut late = |round: usize, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if round == LINK {
                replies[1][22 + byte] ^= 1;
            }
        };
        assert_eq!(stopped(run::<Plain>(&key, 2, 0, &mut late).0), (LINK, Abort::Opening), "{byte}");
    }
}

#[test]
fn each_round_tests_the_reference_string() {
    let (group, keys) = common::pool::cut(&[0, 1], 2, 4, 1, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    for cut in 0..16 {
        let (mut hub, task) = Pool::<Plain>::coordinator(&request).expect("a task");
        let start =
            |i: usize| Pool::<Plain>::party(&crs, &keys[i], &request, &task, 0, &[1; 64]).expect("a start");
        let (mut both, mut sent): (Vec<_>, Vec<_>) = (0..2).map(start).unzip();
        for round in 0..=cut {
            (0..2).for_each(|i| hub.take(i, &sent[i]).expect("a message"));
            let (turn, empty) = (hub.close(&crs).expect("a turn"), Crs::new());
            for i in 0..2 {
                match both[i].round(if round == cut { &empty } else { &crs }, &turn.replies.to(i)) {
                    Ok(Step::Send(m)) if round < cut => sent[i] = m,
                    other => assert!(round == cut && other.err() == Some(Abort::Task), "{round}"),
                }
            }
        }
    }
}

#[test]
fn each_step_runs_once_and_in_order() {
    let (group, keys) = common::pool::cut(&[0, 1], 2, 4, 1, 128);
    let request = Request::new(&group, &[0, 1], 1);
    let shares = || Shares { e: vec![Fp::ONE; 4], mu: vec![[Fp::ONE; 4]] };
    let new = |p: usize| Lister::new(request.setting(), p, &keys[p].kappa(), &[p as u8; 64]);
    let listed = || {
        let mut both = [new(0), new(1)];
        let list = both.each_mut().map(|l| l.list(&[3; 64], shares()).expect("an entry")).concat();
        (both, list)
    };
    let late = Some(Abort::OutOfTurn);
    assert_eq!(new(0).toss(&[], &[0; 64]).err(), late);
    assert_eq!(new(0).ready(&[0; 64]).err(), late);
    assert_eq!(new(0).list(&[3; 64], Shares { e: Vec::new(), mu: Vec::new() }).err(), late);
    let (mut both, list) = listed();
    assert_eq!(both[0].list(&[3; 64], shares()).err(), late);
    assert_eq!(both[0].toss(&list, &[0; 64]).err(), late, "a refusal ends the state");
    assert_eq!(both[1].toss(&list[1..], &[0; 64]).err(), Some(Abort::Form));
    let swapped = [&list[list.len() / 2..], &list[..list.len() / 2]].concat();
    assert_eq!(listed().0[0].toss(&swapped, &[0; 64]).err(), Some(Abort::OwnEntry));
    let (mut both, list) = listed();
    let secrets = both.each_mut().map(|l| l.toss(&list, &[0; 64]).expect("a secret")).concat();
    let linked = both.each_mut().map(|l| l.link(&secrets).expect("shares"));
    assert_eq!(both[0].link(&secrets).err(), late, "one toss");
    let entries = [&linked[0].2[..], &linked[1].2].concat();
    assert_eq!(both[0].settle(&linked[0].1, &entries).err(), late);
    assert_eq!(both[1].settle(&linked[0].1, &entries), Ok(()));
    assert!(both[1].ready(&[0; 64]).is_ok());
    assert_eq!(both[1].ready(&[0; 64]).err(), late, "one pool");
}

#[test]
fn pads_cancel_and_are_new_for_each_pair_and_session() {
    let padded = |own: usize, key: u8, sid: u8| {
        let mut s = Shares { e: vec![Fp::ZERO; 4], mu: vec![[Fp::ZERO; 4]] };
        pad(&mut s, &[key; 64], own, &[2, 5], &[sid; 64]);
        [&s.e[..], &s.mu[0]].concat()
    };
    let apart = |a: Vec<Fp>, b: Vec<Fp>| a.iter().zip(&b).all(|(x, y)| x != y);
    assert!(padded(0, 1, 1).iter().zip(padded(1, 1, 1)).all(|(&x, y)| x + y == Fp::ZERO && x != Fp::ZERO));
    assert!(apart(padded(0, 1, 1), padded(0, 2, 1)) && apart(padded(0, 1, 1), padded(0, 1, 2)));
}

#[test]
fn fresh_bytes_and_sid_make_the_draws_new() {
    let key = common::pool::cut(&[0, 1], 2, 4, 2, 64);
    let all = |number| views(&run::<Plain>(&key, 1, number, &mut |_, _, _| ()).0.expect("a pool").0);
    let (first, again, other) = (all(0), all(0), all(1));
    assert!(first[0].seeds == again[0].seeds && first[0].e == again[0].e);
    assert!(
        first[0].seeds != other[0].seeds && first[0].nu != other[0].nu && first[0].seeds != first[1].seeds
    );
    // Equal bytes under another sid give another secret, and so do other bytes under one sid.
    let request = Request::new(&key.0, &[0, 1], 1);
    let secret = |sid: u8, bytes: u8| {
        let mut one = Lister::new(request.setting(), 0, &key.1[0].kappa(), &[bytes; 64]);
        let shares = Shares { e: vec![Fp::ONE; 4], mu: vec![[Fp::ONE; 4]] };
        let entry = one.list(&[sid; 64], shares).expect("an entry");
        one.toss(&[&entry[..], &entry].concat(), &[0; 64]).expect("a secret")
    };
    assert!(secret(1, 1) == secret(1, 1) && secret(1, 1) != secret(2, 1) && secret(1, 1) != secret(1, 2));
}

#[test]
fn pads_move_the_shares_of_a_pair_alone() {
    let mut key = common::pool::cut(&[0, 1, 2], 3, 4, 2, 64);
    let all = |key: &_| views(&run::<Plain>(key, 1, 0, &mut |_, _, _| ()).0.expect("a pool").0);
    let before = all(&key);
    key.1[0].pairs[2][0] ^= 1;
    key.1[2].pairs[0][0] ^= 1;
    let after = all(&key);
    assert!(before[1].e == after[1].e && before[1].mu == after[1].mu);
    for k in 0..4 {
        assert!(before[0].e[k] != after[0].e[k] && before[0].mu[0][k] != after[0].mu[0][k]);
        assert!(before[0].e[k] + before[2].e[k] == after[0].e[k] + after[2].e[k]);
    }
}

#[test]
fn the_toss_reads_each_secret() {
    let (group, keys) = common::pool::cut(&[0, 1], 2, 4, 1, 128);
    let request = Request::new(&group, &[0, 1], 1);
    let seed = |bytes: [u8; 2]| {
        let mut both = [0, 1].map(|p| Lister::new(request.setting(), p, &keys[p].kappa(), &[bytes[p]; 64]));
        let shares = || Shares { e: vec![Fp::ONE; 4], mu: vec![[Fp::ONE; 4]] };
        let list = both.each_mut().map(|l| l.list(&[3; 64], shares()).expect("an entry")).concat();
        let secrets = both.each_mut().map(|l| l.toss(&list, &[0; 64]).expect("a secret")).concat();
        both[0].link(&secrets).expect("shares").0
    };
    assert!(seed([1, 1]) == seed([1, 1]) && seed([1, 1]) != seed([2, 1]) && seed([1, 1]) != seed([1, 2]));
}

#[test]
fn the_count_makes_a_start_new_under_equal_bytes() {
    let (group, keys) = common::pool::cut(&[0, 1], 2, 4, 2, 64);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
    let nonce = |count, bytes: &[u8; 64]| {
        Pool::<Plain>::party(&crs, &keys[0], &request, &task, count, bytes).map(|p| p.1)
    };
    // sid hashes the nonce. Equal counts and bytes repeat it, which is the limit that the README names.
    assert!(nonce(1, &[1; 64]) != nonce(2, &[1; 64]) && nonce(1, &[1; 64]) != nonce(1 << 56 | 1, &[1; 64]));
    assert!(nonce(1, &[1; 64]) == nonce(1, &[1; 64]) && nonce(1, &[1; 64]) != nonce(1, &[2; 64]));
    let mut last = [0; 64];
    assert_eq!(nonce(1, &last), Err(Abort::Draw));
    last[63] = 1;
    assert!(nonce(1, &last).is_ok());
}

#[test]
fn a_request_or_key_that_does_not_fit_is_refused() {
    let made = || common::pool::cut(&[0, 1, 2], 3, 4, 2, 128);
    let (group, keys) = made();
    let (request, mut crs) = (Request::new(&group, &[0, 1, 2], 2), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let task = |r: &Request| Pool::<Plain>::coordinator(r).map(|c| c.1);
    let own = task(&request).expect("a task");
    let start =
        |key: &Key, crs: &Crs, task: &[u8]| Pool::<Plain>::party(crs, key, &request, task, 0, &[1; 64]).err();
    assert_eq!(start(&keys[0], &crs, &own), None);
    assert_eq!(start(&keys[0], &Crs::new(), &own), Some(Abort::Task));
    // Each part of a request moves the task.
    let moves: [fn(&mut Group); 7] = [
        |g| g.row.core.chain += 1,
        |g| g.row.core.per_block += 2,
        |g| g.row.comb = 64,
        |g| g.follows.far += 1,
        |g| g.name[0] ^= 1,
        |g| g.name[64] ^= 1,
        |g| g.digest[0] ^= 1,
    ];
    for change in moves {
        let mut other = made().0;
        change(&mut other);
        let other = task(&Request::new(&other, &[0, 1, 2], 2)).expect("a task");
        assert_eq!(start(&keys[0], &crs, &other), Some(Abort::Task));
    }
    let longer = task(&Request::new(&group, &[0, 1, 2], 1)).expect("a task");
    assert_eq!(start(&keys[0], &crs, &longer), Some(Abort::Task));
    // A key for another party, set, row or public key, or with weak pair keys.
    let faults: [fn(&mut Key); 10] = [
        |k| k.id = 3,
        |k| k.set[2] = 3,
        |k| k.row ^= 1,
        |k| k.group[0] ^= 1,
        |k| k.pairs.truncate(2),
        |k| k.pairs[1] = [0; 32],
        |k| k.pairs[1] = k.pairs[2],
        |k| k.pairs[0] = [0; 32],
        |k| k.pairs[0] = k.pairs[4],
        |k| k.pairs[0] = k.pairs[2],
    ];
    for fault in faults {
        let mut key = made().1.remove(0);
        fault(&mut key);
        assert_eq!(start(&key, &crs, &own), Some(Abort::Task));
    }
    // Sets, counts and rows with no task.
    for (set, blocks) in [
        (&[0, 1][..], 1),
        (&[0, 1, 2, 3], 1),
        (&[0, 2, 1], 1),
        (&[0, 1, 5], 1),
        (&[0, 1, 2], 0),
        (&[0, 1, 2], usize::MAX),
    ] {
        assert_eq!(task(&Request::new(&group, set, blocks)).err(), Some(Abort::Task));
    }
    let rows: [fn(&mut Group); 5] = [
        |g| g.row.core.chain = 24,
        |g| g.row.core.chain = 2,
        |g| g.row.core.per_block = 1025,
        |g| g.row.core.t = 4,
        |g| g.row.comb = 32,
    ];
    for change in rows {
        let mut other = made().0;
        change(&mut other);
        assert_eq!(task(&Request::new(&other, &[0, 1, 2], 1)).err(), Some(Abort::Task));
    }
}
