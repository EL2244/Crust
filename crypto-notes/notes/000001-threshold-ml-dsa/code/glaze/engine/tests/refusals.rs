//! Each check that the pool's coins meet refuses a planted fault beside a twin that passes: a false opening inside
//! the engine fails its final check, a false MAC that the engine leaves fails glaze's MAC check, and a task or a
//! message of the wrong form is refused.
#[allow(dead_code)]
mod common;
use common::Fail;
use glaze_engine::place::Placement;
use glaze_engine::{Pool, Request};
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort;
use moulin_mpc::session::Step;

const T: usize = 8;

fn says(f: &Fail, word: &str) -> bool {
    matches!(f, Fail::Party(_, why) if why.contains(word))
}

/// A change of one message of the pool's session, by its step in the offline phase, party and direction.
fn tamper(meter: &mut Meter, step: usize, party: usize, from_party: bool, change: fn(Vec<u8>) -> Vec<u8>) {
    meter.tamper(move |hop, bytes| {
        let here = hop.phase == Phase::Offline
            && hop.step == step
            && hop.party == party
            && hop.from_party == from_party;
        Some(if here { change(bytes) } else { bytes })
    });
}

fn flip(mut b: Vec<u8>) -> Vec<u8> {
    b[0] ^= 1;
    b
}

fn cut(mut b: Vec<u8>) -> Vec<u8> {
    b.pop();
    b
}

#[test]
fn a_false_opening_fails_the_final_check() {
    // Step 5 is the program's second round of openings; party 2's share of its first value is one off, so that value
    // opens false for all. The lattice engine's final check sees it.
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    let mut meter = Meter::new(T);
    tamper(&mut meter, 5, 2, true, flip);
    let r = common::whole::<Lattice>(&mut meter, T, 3, seeds);
    assert!(matches!(&r, Err(f) if says(f, "Openings")), "{r:?}");
    let mut meter = Meter::new(T);
    tamper(&mut meter, 5, 2, true, |b| b);
    common::whole::<Lattice>(&mut meter, T, 3, seeds).expect("the twin signs");
}

#[test]
fn a_false_mac_from_the_engine_ends_the_pool() {
    // Signer 3's share of one MAC that the engine left is one off; its check share is then false though its commitment
    // opens, and glaze's MAC check ends the pool.
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    let mut meter = Meter::new(T);
    let r = common::whole_changed::<Plain>(&mut meter, T, 2, seeds, &|coins| {
        coins[3].shares_mut()[5].macs[2][0] += Fp::new(1)
    });
    assert!(matches!(&r, Err(f) if says(f, "Nobody")), "{r:?}");
    let mut meter = Meter::new(T);
    common::whole_changed::<Plain>(&mut meter, T, 2, seeds, &|_| {}).expect("the twin signs");
}

#[test]
fn a_task_of_another_pool_is_refused() {
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    let (group, keys) = common::deal(T, seeds).expect("a key");
    let set: Vec<usize> = (0..T).collect();
    let request = Request::new(&group, &set, 2);
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("within the caps");
    let other = Request::new(&group, &set, 3);
    let (_, wrong) = Pool::<Plain>::coordinator(&other).map_err(|_| ()).expect("a coordinator");
    let (_, right) = Pool::<Plain>::coordinator(&request).map_err(|_| ()).expect("a coordinator");
    let started = Pool::<Plain>::party(&crs, &keys[0], &request, &wrong, &[5; 64]);
    assert!(matches!(started, Err(moulin_mpc::error::Abort::Task)));
    assert!(Pool::<Plain>::party(&crs, &keys[0], &request, &right, &[5; 64]).is_ok(), "the twin starts");
    // A pool past the engine's caps, or a set that does not rise, has no task.
    let big = Request::new(&group, &set, 200_000 / group.per_block());
    assert!(Pool::<Plain>::coordinator(&big).is_err());
    let unordered = Request::new(&group, &[1, 0, 2, 3, 4, 5, 6, 7], 2);
    assert!(Pool::<Plain>::coordinator(&unordered).is_err());
    // A key with too few, zero or repeated pair keys, a number outside the set, or another group does not start.
    let mut keys = keys;
    keys[1].pairs.truncate(T - 1);
    (keys[2].id, keys[2].pairs[2]) = (T, [9; 32]);
    keys[3].group[0] ^= 1;
    keys[4].pairs[7] = [0; 32];
    keys[5].pairs[7] = keys[5].pairs[0];
    let nonce =
        |k: &glaze::session::Key| Pool::<Plain>::party(&crs, k, &request, &right, &[5; 64]).map(|x| x.1);
    let first = nonce(&keys[6]).expect("a start");
    for at in [0, 63] {
        let mut bytes = [5; 64];
        bytes[at] ^= 1;
        let moved = Pool::<Plain>::party(&crs, &keys[6], &request, &right, &bytes).expect("a start").1;
        assert!(moved != first, "byte {at}");
    }
    // The first message follows from the own key too, and a weak own key does not start.
    keys[6].pairs[6][31] ^= 1;
    assert!(nonce(&keys[6]).expect("a start") != first);
    for weak in [[0; 32], keys[7].pairs[0]] {
        keys[7].pairs[7] = weak;
        assert!(matches!(nonce(&keys[7]), Err(Abort::Task)));
    }
    for i in 1..6 {
        let started = Pool::<Plain>::party(&crs, &keys[i], &request, &right, &[5; 64]);
        assert!(matches!(started, Err(Abort::Task)), "{i}");
    }
    // A share for another signer set does not start a session for this one.
    keys[0].set = vec![0, 1, 2, 3, 4, 5, 6, 9];
    let started = Pool::<Plain>::party(&crs, &keys[0], &request, &right, &[5; 64]);
    assert!(matches!(started, Err(moulin_mpc::error::Abort::Task)));
}

#[test]
fn a_request_outside_its_row_or_the_caps_is_refused_at_once() {
    let (group, _) = common::deal(T, Seeds::Fixed("glaze-engine/refusals")).expect("a key");
    let placed = |set: &[usize], blocks| Request::new(&group, set, blocks).placement().is_ok();
    let set = [0, 1, 2, 3, 4, 5, 6, 7];
    assert!(placed(&set, 2), "the twin has a placement");
    // Seven signers, nine signers, and a party that the row lacks.
    assert!(!placed(&set[..7], 2) && !placed(&[0, 1, 2, 3, 4, 5, 6, 7, 8], 2));
    assert!(!placed(&[0, 1, 2, 3, 4, 5, 6, 8], 2));
    // A repeated member, a single signer, and a number from 128 on, in rows that admit them.
    assert!(!placed(&[0, 0, 2, 3, 4, 5, 6, 7], 2));
    for (set, parties, fits) in
        [(&[0, 1][..], 2, true), (&[0], 1, false), (&[0, 127], 200, true), (&[0, 128], 200, false)]
    {
        let (cut, _) = common::cut(set.len(), 4, 1, Seeds::Fixed("glaze-engine/refusals")).expect("a key");
        let mut cut = std::sync::Arc::into_inner(cut).expect("one owner");
        cut.parts().row.n = parties;
        assert_eq!(Request::new(&cut, set, 1).placement().is_ok(), fits, "{set:?}");
    }
    // Among nine parties a set of eight with party 8 fits, and all nine do not.
    let (wide, _) = common::deal(T, Seeds::Fixed("glaze-engine/refusals")).expect("a key");
    let mut wide = std::sync::Arc::into_inner(wide).expect("one owner");
    wide.parts().row.n = 9;
    assert!(Request::new(&wide, &[0, 1, 2, 3, 4, 5, 6, 8], 2).placement().is_ok());
    assert!(Request::new(&wide, &[0, 1, 2, 3, 4, 5, 6, 7, 8], 2).placement().is_err());
    // A chain that is longer than the proof covers.
    for (chain, fits) in [(22, true), (23, false), (65_549, false)] {
        let (cut, _) = common::cut(2, chain, 1, Seeds::Fixed("glaze-engine/refusals")).expect("a key");
        assert_eq!(common::request(&cut, 1).placement().is_ok(), fits, "{chain}");
    }
    // Counts that would fill the memory or pass the width of a word.
    let start = std::time::Instant::now();
    for blocks in [0, 1 << 28, 1 << 32, usize::MAX / 8, usize::MAX / 4 + 2, usize::MAX] {
        assert!(!placed(&set, blocks), "{blocks}");
    }
    assert!(Placement::new(1, usize::MAX).is_none() && Placement::new(1 << 20, usize::MAX / 4).is_none());
    assert!(start.elapsed().as_millis() < 500);
    // The caps at their edges: 176 ciphertexts bind a long chain, and 192 pairs a short one.
    for (attempts, chain, size) in [(1_000, 1_295, [176, 183]), (49_152, 10, [162, 192])] {
        let place = Placement::new(attempts, chain).expect("within the caps");
        assert_eq!([place.layout().ciphertexts(), place.layout().pairs()], size);
        assert!(Placement::new(attempts, chain + 1).is_none());
    }
    // One more attempt takes the pairs from 191 to 193.
    assert!(Placement::new(39_789, 15).is_some() && Placement::new(39_790, 15).is_none());
}

#[test]
fn a_reference_string_that_lacks_the_pool_is_refused_at_each_step() {
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    let (group, keys) = common::cut(2, 4, 1, seeds).expect("a key");
    let (request, mut crs, bare) = (common::request(&group, 1), Crs::new(), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let start =
        |crs: &Crs, i: usize, task: &[u8]| Pool::<Plain>::party(crs, &keys[i], &request, task, &[5; 64]);
    // The reference string is missing at the start, at the reply of round missing, or never.
    let run = |missing: usize| {
        let (mut coordinator, task) = Pool::<Plain>::coordinator(&request)?;
        let started = [start(&crs, 0, &task)?, start(if missing == 0 { &bare } else { &crs }, 1, &task)?];
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = started.into_iter().unzip();
        for round in 1.. {
            for i in 0..2 {
                coordinator.take(i, &messages[i])?;
            }
            let turn = coordinator.close(&bare)?;
            for i in 0..2 {
                let lent = if missing == round && i == 1 { &bare } else { &crs };
                if let Step::Send(message) = parties[i].round(lent, &turn.replies.to(i))? {
                    messages[i] = message;
                }
            }
            if turn.done.is_some() {
                return Ok(round);
            }
        }
        Err(Abort::OutOfTurn)
    };
    let rounds = run(usize::MAX).expect("the twin ends, and its coordinator reads no reference string");
    for missing in 0..=rounds {
        assert_eq!(run(missing), Err(Abort::Task), "{missing}");
    }
}

#[test]
fn truncated_messages_are_refused() {
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    for step in 1..8 {
        let mut meter = Meter::new(T);
        tamper(&mut meter, step, 1, false, cut);
        let r = common::whole::<Plain>(&mut meter, T, 3, seeds);
        assert!(matches!(&r, Err(f) if says(f, "Form")), "step {step}: {r:?}");
    }
    let mut meter = Meter::new(T);
    tamper(&mut meter, 3, 1, false, |b| b);
    common::whole::<Plain>(&mut meter, T, 3, seeds).expect("the twin signs");
}

#[test]
fn a_shifted_share_of_e_ends_the_pool() {
    // Signer 4 shifts its share of E by d0 in every attempt after the engine, and so in its leaves, link shares and
    // scores; the coordinator sums the links as it should. The opened links move by lambda' d0, and the MAC check that
    // the engine's MACs allow ends the pool. The twin shifts nothing and signs.
    let seeds = Seeds::Fixed("glaze-engine/refusals");
    let d0 = Fp::new(59_484_748_980);
    let mut meter = Meter::new(T);
    let r = common::whole_changed::<Plain>(&mut meter, T, 2, seeds, &|coins| {
        for coin in coins[4].shares_mut() {
            coin.e += d0;
        }
    });
    assert!(matches!(&r, Err(f) if says(f, "Nobody")), "{r:?}");
    let mut meter = Meter::new(T);
    common::whole_changed::<Plain>(&mut meter, T, 2, seeds, &|_| {}).expect("the twin signs");
}

/// On a centred row the task names the file, the key must be tested at the row, and the chain may have 23 bits.
#[test]
fn a_centred_pool_names_its_file() {
    use common::glaze_run::{Listed, REDUCED};
    let key = (0..8).find_map(|s| Listed::deal(&[17, 112], s, 1).ok()).expect("a key").under_reduced();
    let group = || key.group(17, Some((REDUCED, key.assumed(17, REDUCED)))).expect("a group");
    let (mut other, set) = (group(), (0..T).collect::<Vec<usize>>());
    other.parts().name.as_mut().expect("a name")[64] ^= 1;
    let request = Request::new(&group(), &set, 2);
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("within the caps");
    let task = |g: &glaze::session::Group| {
        Pool::<Plain>::coordinator(&Request::new(g, &set, 2)).map_err(|_| ()).expect("a task").1
    };
    let starts = |number, task: &[u8]| {
        Pool::<Plain>::party(&crs, &key.keys(number)[0], &request, task, &[5; 64]).is_ok()
    };
    assert!(starts(17, &task(&group())) && !starts(17, &task(&other)) && !starts(112, &task(&group())));
    for (chain, fits) in [(23, true), (24, false)] {
        other.parts().row.chain = chain;
        assert_eq!(Request::new(&other, &set, 1).placement().is_ok(), fits, "{chain}");
    }
    // The engine's coins carry the name, and the signers sign on them.
    let (g, seeds) = (std::sync::Arc::new(group()), Seeds::Fixed("glaze-engine/centred"));
    let mut meter = Meter::new(T);
    let (mut signers, set, pre) =
        common::pool::<Plain>(&mut meter, &g, key.keys(17), 12, seeds, &|_| {}).expect("a pool");
    let sig = common::glaze_run::sign(&mut meter, &g, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0);
    harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig.expect("signed"));
}

/// The task names of specs/glaze-centred.md, section 9.
#[test]
fn the_task_of_a_centred_pool_is_the_specifications() {
    use glaze::{centred, list};
    let spec = include_str!("../../../../specs/glaze-centred.md");
    let bytes = |hex: &str| -> Vec<u8> {
        (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex")).collect()
    };
    let word = |head: &str, at: usize| {
        let line = spec.lines().find(|l| l.starts_with(head)).expect("a line");
        bytes(line.split_whitespace().nth(at).expect("a word"))
    };
    for (number, head) in [(12, "12   0c"), (26, "26   1a")] {
        let (row, file) = (list::row(number).expect("a row"), common::glaze_run::REDUCED);
        let zeros = vec![[0; 256]; row.format.l() + row.format.k()];
        let public = || glaze::fips::Public::of_key(row.format, [1; 32], &zeros);
        let pd = word(&format!("pd, row {number}"), 3).try_into().expect("64 bytes");
        let kept = centred::Passed { row: number, bd: centred::digest(&[1; 32], file), pd };
        let list = list::List::new(&row, &[number], &[]).expect("a list");
        let tables = centred::install(&public(), &list, number, file, Some(kept)).ok();
        let proof = glaze_proof::Params::level192();
        let g = glaze::dealer::group_listed(number, proof, public(), Some(zeros.clone()), tables)
            .expect("a group");
        let task = Pool::<Plain>::coordinator(&common::request(&g, 40)).map_err(|_| ()).expect("a task").1;
        assert!(task.windows(16).any(|w| w == word(head, 2)), "{number}");
    }
}

#[test]
fn a_number_outside_the_set_with_an_own_key_is_refused() {
    let (group, mut keys) = common::deal(T, Seeds::Fixed("glaze-engine/refusals")).expect("a key");
    let request = Request::new(&group, &(0..T).collect::<Vec<_>>(), 2);
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("within the caps");
    let (_, task) = Pool::<Plain>::coordinator(&request).map_err(|_| ()).expect("a coordinator");
    keys[2].id = T;
    keys[2].pairs.push([9; 32]);
    assert!(glaze::session::own_apart(&keys[2].pairs, T));
    let started = Pool::<Plain>::party(&crs, &keys[2], &request, &task, &[5; 64]);
    assert!(matches!(started, Err(Abort::Task)), "outside the set");
}
