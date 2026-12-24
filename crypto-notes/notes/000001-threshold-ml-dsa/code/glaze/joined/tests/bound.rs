//! The bound form: whole runs, bytes and rounds, and each refusal beside a twin that passes.
#[allow(dead_code)]
mod common;
use common::bound::{self, BUILD, Desk};
use common::run::{self, SMALL};
use glaze_joined::bound::coordinator::{Block, Trunk, sums};
use glaze_joined::bound::pool::{CUT, Party, dealt};
use glaze_joined::bound::sign::Signer;
use glaze_joined::bound::{GATE, branch, first, gate, link, next, part, revealed, seal};
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::{BOUND, Form};
use glaze_joined::keys::Key;
use glaze_joined::pool::{Pool, Request};
use glaze_joined::sign::{Abort, Approval};
use glaze_joined::wire::{self, HEAD};
use harness::meter::{Meter, Phase, Silence};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort as Ended;
use std::sync::Arc;

const FORM: Form = Form { kind: BOUND, level: 192 };
const WIDE: Form = Form { kind: BOUND, level: 228 };
const SEEDS: Seeds = Seeds::Fixed("glaze-joined/bound");
const M: &[u8] = b"a message";
/// With a chain of 4 and 128 points the request that brings the list has this number.
const LIST: usize = 10;

#[test]
fn stock_verifiers_accept() {
    for form in [FORM, WIDE] {
        let (key, group) = bound::dealt_key(form, SMALL, 0, 1);
        let (group, mut meter) = (Arc::new(group), Meter::new(5));
        bound::whole::<Plain>(&mut meter, &group, key.keys(SMALL), 3, SEEDS).expect("a signature");
        let (key, group) = bound::dealt_key(form, 211, 0, 4);
        bound::short(&mut Meter::new(7), &Arc::new(group), key.keys(211), SEEDS).expect("a signature");
    }
}

#[test]
fn a_pool_on_the_lattice_engine_takes_two_rounds_for_each() {
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128);
    let (request, mut crs, mut meter) = (Request::new(&group, &[0, 1], 2), Crs::new(), Meter::new(2));
    request.expand(&mut crs).expect("within the caps");
    meter.begin(Phase::Offline);
    let (ready, pool) =
        bound::session::<Lattice>(&mut meter, &crs, &keys, &request, SEEDS, 0).expect("a pool");
    assert!(ready.iter().all(|r| r.plain().public() == pool.plain));
    // The plain form takes 17 rounds here.
    assert_eq!(meter.of(Phase::Offline).rounds, 2 * 17 + 2);
}

#[test]
fn bytes_are_those_of_the_specification() {
    for (t, form, listed) in [(5, FORM, 64), (4, FORM, 64), (5, WIDE, 64), (4, WIDE, 2 * 2816)] {
        let mut d = Desk::under(t, form, 1, "bytes");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let (seeds, each) = d.reveal(&mut block, M);
        let scores = d.score(&mut block, &each);
        let call = block.prove_requests(0);
        let (gates, digest) = (4 * GATE, if form == FORM { 48 } else { 64 });
        assert_eq!((block.reveal_request().len(), seeds[0].len()), (12 + 5 * 64 + listed, gates + 64));
        assert_eq!((each[0].len(), scores[0].len()), (12 + 32 + 2 * 64, gates + 11));
        assert_eq!(call[0].len(), 14 + 32 + 2816 + 64 + 5 * 64 + 28);
        let proofs = d.prove(&call);
        let each = block.answer_requests(&proofs).expect("requests");
        let others: usize = proofs[6 - t..].iter().map(|p| 2 + p.len() - gates - 22).sum();
        assert!(each[0].len() == 12 + 32 + 5 * 22 + others && proofs[0].len() > gates + 22 + digest + 16_628);
    }
}

#[test]
fn a_key_serves_its_own_form_only() {
    let ((group, keys), (plain, bare)) =
        (common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128), common::pool::cut(&[0, 1], 2, 4, 2, 128));
    for (g, k, gated) in [(&group, &keys, true), (&plain, &bare, false)] {
        let (request, mut crs) = (Request::new(g, &[0, 1], 1), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        let task = Trunk::<Plain>::new(&request).expect("a task").1;
        let open = Party::<Plain>::open(&k[0], &request, &task, &BUILD, 0, &[1; 64]).err();
        let start = Pool::<Plain>::party(&crs, &k[0], &request, &task, 0, &[1; 64]).err();
        assert_eq!([open, start], if gated { [None, Some(Ended::Task)] } else { [Some(Ended::Task), None] });
    }
    // A signer of the bound form takes no pool under a plain key, nor the pool of another party.
    let (group, keys) = run::small(5, 2, 0);
    let ready = dealt(&group, &keys, 1, &[1; 32], &|_| ()).expect("a pool").0.remove(0);
    let first = keys.into_iter().next().expect("a key");
    assert_eq!(Signer::new(group, first).take(ready), Err(Abort::Key));
    let (key, group) = bound::dealt_key(FORM, SMALL, 0, 1);
    let group = Arc::new(group);
    for place in [1, 0] {
        let ready = dealt(&group, &key.keys(SMALL), 1, &[1; 32], &|_| ()).expect("a pool").0.remove(place);
        let taken = Signer::new(group.clone(), key.keys(SMALL).remove(0)).take(ready);
        assert_eq!(taken.err(), (place == 1).then_some(Abort::Key));
    }
    // Nor a pool that was made under another pair key, set, share or rest.
    let changes: [fn(&mut Key); 5] = [
        |k| k.pairs[3][0] ^= 1,
        |k| k.set.truncate(4),
        |k| k.share.fill([0; 256]),
        |k| k.share[14][255] ^= 1,
        |k| k.tested.rest.x[14][255] ^= 1,
    ];
    for change in changes {
        let ready = dealt(&group, &key.keys(SMALL), 1, &[1; 32], &|_| ()).expect("a pool").0.remove(0);
        let mut other = key.keys(SMALL).remove(0);
        change(&mut other);
        assert_eq!(Signer::new(group.clone(), other).take(ready), Err(Abort::Key));
    }
}

#[test]
fn a_pool_starts_on_its_task_and_steps_on_its_gates() {
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1, 2], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1, 2], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let (mut trunk, task) = Trunk::<Plain>::new(&request).expect("a task");
    let open = |i: usize, task: &[u8], bytes| {
        Party::<Plain>::open(&keys[i], &request, task, &BUILD, 0, &[bytes; 64])
    };
    let other = Trunk::<Plain>::new(&Request::new(&group, &[0, 1, 2], 2)).expect("a task").1;
    assert_eq!((open(0, &other, 1).err(), open(0, &task, 0).err()), (Some(Ended::Task), Some(Ended::Draw)));
    let unnamed = Party::<Plain>::open(&keys[0], &request, &task, &[0; 32], 0, &[1; 64]);
    assert_eq!(unnamed.err(), Some(Ended::Task));
    let (mut parties, strings): (Vec<_>, Vec<_>) =
        (0..3).map(|i| open(i, &task, 1).expect("a start")).unzip();
    assert_eq!(trunk.take(0, &[0; 64]), Err(Ended::OutOfTurn));
    assert_eq!(trunk.strings(&strings[..2]), Err(Ended::OutOfTurn));
    assert_eq!(trunk.strings(&[vec![0; 63], vec![0; 64], vec![0; 64]]), Err(Ended::Message));
    let list = trunk.strings(&strings).expect("a list");
    // A list of another length or with another string at the own place, and gates before a request.
    let mut swapped = list.clone();
    swapped[127] ^= 1;
    assert_eq!(parties[1].take(&list[1..]), Err(Ended::Form));
    assert_eq!(parties[1].take(&swapped), Err(Ended::OwnEntry));
    assert_eq!(parties[1].start(&crs, &keys[1], &[0; GATE]), Err(Ended::OutOfTurn));
    let gates: Vec<Vec<u8>> = parties.iter_mut().map(|p| p.take(&list).expect("gates")).collect();
    assert_eq!(parties[1].take(&list), Err(Ended::OutOfTurn), "a second request in a round");
    assert_eq!(trunk.gates(&[gates[0].clone(), gates[1].clone(), vec![0; 65]]), Err(Ended::Message));
    assert!(
        sums(3, &[gates[0].clone(), gates[1].clone(), vec![0; 63]]).is_none() && sums(2, &gates).is_none()
    );
    let due = trunk.gates(&gates).expect("sums");
    // False gates, another key and a missing reference string change nothing.
    for at in [0, GATE - 1] {
        let mut other = due[1];
        other[at] ^= 1;
        assert_eq!(parties[1].start(&crs, &keys[1], &other), Err(Ended::Echo));
    }
    assert_eq!(parties[1].start(&crs, &keys[1], &due[1][1..]), Err(Ended::Echo));
    assert_eq!(parties[1].start(&crs, &keys[2], &due[1]), Err(Ended::Task));
    let (_, mut changed) = common::pool::cut_in(FORM, &[0, 1, 2], 2, 4, 2, 128);
    changed[1].pairs[2][0] ^= 1;
    assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    changed[1].pairs[2][0] ^= 1;
    changed[1].pairs[1][0] ^= 1;
    assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    changed[1].pairs[1][0] ^= 1;
    changed[1].row = 206;
    assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    changed[1].row = SMALL;
    for form in [Form { kind: 3, level: 192 }, WIDE] {
        changed[1].form = form;
        assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    }
    changed[1].form = FORM;
    changed[1].tested.kappa[127] += 1;
    assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    changed[1].tested.kappa[127] -= 1;
    changed[1].set.truncate(2);
    assert_eq!(parties[1].start(&crs, &changed[1], &due[1]), Err(Ended::Task));
    assert_eq!(parties[1].start(&Crs::new(), &keys[1], &due[1]), Err(Ended::Task));
    assert_eq!(parties[1].pass(&crs, &due[1]).err(), Some(Ended::OutOfTurn));
    for i in 0..3 {
        trunk.take(i, &parties[i].start(&crs, &keys[i], &due[i]).expect("a nonce")).expect("a message");
    }
    assert_eq!(parties[1].start(&crs, &keys[1], &due[1]), Err(Ended::OutOfTurn));
    let turn = trunk.close(&crs).expect("a turn");
    let (asked, front) = (turn.to(1), CUT + 3 * 64);
    let mut long = asked.clone();
    long[0] += 1;
    assert_eq!(parties[1].take(&asked[..front - 1]), Err(Ended::Form));
    assert_eq!(parties[1].take(&long), Err(Ended::Form));
    assert_eq!(parties[1].take(&[&asked[..], &[0]].concat()), Err(Ended::Form));
    let gates: Vec<Vec<u8>> = (0..3).map(|i| parties[i].take(&turn.to(i)).expect("gates")).collect();
    let next = trunk.gates(&gates).expect("sums");
    assert_eq!(parties[1].pass(&crs, &due[1]).err(), Some(Ended::Echo), "the gates of the round before");
    assert_eq!(parties[1].pass(&Crs::new(), &next[1]).err(), Some(Ended::Task));
    assert!(parties[1].pass(&crs, &next[1]).is_ok());
    assert_eq!(parties[1].pass(&crs, &next[1]).err(), Some(Ended::OutOfTurn));
}

/// Where and why a pool ends under a changed request.
fn stopped(change: bound::Change) -> Option<(usize, usize, Ended)> {
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1, 2], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1, 2], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    match bound::changed::<Plain>(&mut Meter::new(3), &crs, &keys, &request, SEEDS, 0, change).err()? {
        (place, round, Silence::Aborted(why)) => Some((place, round, why)),
        _ => panic!("a party is silent"),
    }
}

#[test]
fn all_who_step_hold_one_common_part() {
    assert_eq!(stopped(&mut |_, _| ()), None);
    let front = CUT + 3 * 64;
    // One signer gets another common part, or another digest of a private part that is not its own. The last
    // delivery has no common part.
    let commons = [1, 4, LIST, LIST + 2].map(|at| (at, front));
    for (at, byte) in commons.into_iter().chain([1, 4, LIST + 7].map(|at| (at, CUT))) {
        let mut change = |round: usize, requests: &mut [Vec<u8>]| {
            if round == at {
                requests[1][byte] ^= 1;
            }
        };
        assert_eq!(stopped(&mut change), Some((0, at, Ended::Echo)));
    }
    // All get the last byte of the common part as a private part, under true digests. Nobody sends a gate.
    let mut shifted = |round: usize, requests: &mut [Vec<u8>]| {
        if round == LIST + 1 {
            let last = requests[0][requests[0].len() - 1];
            let parts: Vec<u8> = (0..3).flat_map(|i| part(i, &[last])).collect();
            requests.iter_mut().for_each(|r| r[CUT..front].copy_from_slice(&parts));
            requests.iter_mut().for_each(|r| r[0] -= 1);
        }
    };
    assert_eq!(stopped(&mut shifted), Some((0, LIST + 1, Ended::Form)));
}

#[test]
fn a_list_without_the_own_entry_gets_no_gate() {
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    // The meter counts a round for the gates of each request and one for its step.
    for (at, longer, rounds) in
        [(LIST, false, 2 * LIST + 2), (LIST, true, 2 * LIST + 2), (LIST + 1, false, 2 * (LIST + 1) + 3)]
    {
        let mut foreign = |round: usize, requests: &mut [Vec<u8>]| {
            for r in requests.iter_mut().filter(|_| round == at) {
                if longer {
                    r[0] += 1;
                    r.push(0);
                } else {
                    r[CUT + 2 * 64] ^= 1;
                }
            }
        };
        let mut meter = Meter::new(2);
        meter.begin(Phase::Offline);
        assert!(bound::changed::<Plain>(&mut meter, &crs, &keys, &request, SEEDS, 0, &mut foreign).is_err());
        assert_eq!(meter.of(Phase::Offline).rounds as usize, rounds);
    }
}

#[test]
fn each_step_of_a_block_waits_for_its_gates() {
    let mut d = Desk::new(FORM, 3, "order");
    let head = commit_request(&d.pool.plain, 0);
    let with = |n: usize| [&head[..], &vec![0; n]].concat();
    let (no, gates) = (Err(Abort::Coordinator), Err(Abort::Gates));
    assert_eq!(bound::reveal(&mut d.signers[0], &with(6 * 64), M), no);
    assert_eq!(d.signers[0].commit(&head, &[0; 32]), Err(Abort::Bytes));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    assert_eq!(d.signers[0].commit(&head, &[2; 32]), no, "a second Commit");
    assert_eq!(d.signers[0].score(&with(GATE + 128)), no);
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let reveal = block.reveal_request();
    for r in [&reveal[..HEAD + 5 * 64 - 1], &reveal[..reveal.len() - 1], &[&reveal[..], &[0]].concat()] {
        assert_eq!(bound::reveal(&mut d.signers[0], r, M), Err(Abort::Malformed));
    }
    let mut foreign = reveal.clone();
    foreign[HEAD + 63] ^= 1;
    assert_eq!(bound::reveal(&mut d.signers[0], &foreign, M), no);
    let approval = Approval { key: &[0; 64], set: &pool.plain.set, message: M };
    assert_eq!(d.signers[0].reveal(&reveal, &approval), Err(Abort::Key));
    let (seeds, each) = d.reveal(&mut block, M);
    assert_eq!(bound::reveal(&mut d.signers[0], &reveal, M), no, "a second Reveal");
    let flipped = |r: &[u8], at: usize| {
        let mut r = r.to_vec();
        r[HEAD + at] ^= 1;
        r
    };
    assert_eq!(d.signers[0].score(&each[0][..HEAD + GATE - 1]), Err(Abort::Malformed));
    assert_eq!(d.signers[0].score(&[&each[0][..], &[0]].concat()), Err(Abort::Malformed));
    assert_eq!(
        (d.signers[0].score(&flipped(&each[0], 0)), d.signers[0].score(&each[1])),
        (gates.clone(), gates.clone())
    );
    assert_eq!((d.signers[0].prove(&each[0]), d.signers[0].answer(&each[0])), (no.clone(), no.clone()));
    d.score(&mut block, &each);
    assert_eq!(d.signers[0].score(&each[0]), no, "a second Score");
    let call = block.prove_requests(0);
    let old = [&head[..], &sums(5, &seeds).expect("gates")[0], &call[0][HEAD + GATE..]].concat();
    assert_eq!(
        (d.signers[0].prove(&flipped(&call[0], GATE - 1)), d.signers[0].prove(&old)),
        (gates.clone(), gates.clone())
    );
    assert_eq!(d.signers[0].answer(&call[0]), no);
    let proofs = d.prove(&call);
    assert_eq!(d.signers[0].prove(&block.prove_requests(1)[0]), no, "a second leaf");
    block.prove_requests(0);
    let each = block.answer_requests(&proofs).expect("requests");
    assert_eq!(d.signers[0].answer(&flipped(&each[0], 5)), gates);
    assert!(d.signers[0].answer(&each[0]).is_ok());
    assert_eq!(d.signers[0].answer(&each[0]), no, "a response asked twice");
    // A false call on true gates spends the block, and a retired block takes no step.
    let committed = d.commit(1, 7);
    let mut block = Block::new(&group, &pool, 1, &committed).expect("sums");
    let (_, each) = d.reveal(&mut block, M);
    d.signers[1].retire(1).expect("a block");
    assert_eq!((d.signers[1].score(&each[1]), d.signers[1].retire(3)), (no.clone(), Err(Abort::Coordinator)));
    let committed = d.commit(2, 7);
    let mut block = Block::new(&group, &pool, 2, &committed).expect("sums");
    let (_, each) = d.reveal(&mut block, M);
    d.score(&mut block, &each);
    let call = block.prove_requests(0);
    assert_eq!(d.signers[0].prove(&flipped(&call[0], GATE + 2)), no);
    assert_eq!(d.signers[0].prove(&call[0]), no);
    assert!(d.signers[1].prove(&call[1]).is_ok());
}

#[test]
fn a_split_request_opens_no_seal() {
    // One signer approves another message, gets other challenges or another call. The replies of all stay shut: under
    // the gates that the coordinator holds, those of the others open to other bytes than in the run with no split.
    let mut whole: Vec<Vec<Vec<u8>>> = Vec::new();
    for step in [3, 0, 1, 2] {
        let mut d = Desk::new(FORM, 1, "split");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let request = block.reveal_request();
        let message = |i: usize| if step == 0 && i == 3 { &b"another"[..] } else { M };
        let seeds = d.all(|i, s| bound::reveal(s, &request, message(i))).expect("replies");
        let digests = wire::arrays::<64>(&request[HEAD..]);
        let (mu, plain) =
            (glaze::fips::mu(&group.public, M), |x: &[u8]| [&x[..HEAD], &x[HEAD + GATE..]].concat());
        let mut node = revealed(&pool.trunk, 0, &mu, &wire::bound(&digests[..5], &digests[5]));
        let mut open = |at: usize, node: &[u8; 64], replies: &[Vec<u8>]| {
            let keys = sums(5, replies).expect("gates");
            let one = |i: usize| {
                let mut out = replies[i][4 * GATE..].to_vec();
                seal(&group.digest, &pool.plain.set, node, i, &keys[i], &mut out);
                out
            };
            let opened = Vec::from_iter([0, 1, 2, 4].map(one));
            if step == 3 {
                whole.push(opened);
            } else {
                assert!(
                    (0..4).all(|i| (opened[i] == whole[at][i]) == (at < step)),
                    "step {step}, reply {at}"
                );
            }
        };
        open(0, &node, &seeds);
        assert_eq!(block.take_seeds(M, &seeds), step > 0);
        if step == 0 {
            continue;
        }
        let mut each = block.score_requests((0..2).map(|k| block.steer(k)).collect());
        each[3][HEAD + GATE] ^= (step == 1) as u8;
        let scores = d.all(|i, s| s.score(&each[i])).expect("replies");
        node = branch(&node, 3, &plain(&each[0]));
        open(1, &node, &scores);
        let passing = block.take_scores(&scores) && block.passing() == [0, 1];
        assert_eq!(passing, step > 1);
        if step == 1 {
            let call = [&request[..HEAD], &sums(5, &scores).expect("gates")[0][..]].concat();
            assert_eq!(d.signers[0].prove(&call), Err(Abort::Gates));
            continue;
        }
        let (other, mut call) = (block.prove_requests(1), block.prove_requests(0));
        if step == 2 {
            call[3] = other[3].clone();
        }
        let proofs = d.prove(&call);
        open(2, &branch(&node, 4, &plain(&call[0])), &proofs);
        let each = block.answer_requests(&proofs).expect("requests");
        let answers: Vec<_> = (0..5).map(|i| d.signers[i].answer(&each[i]).err()).collect();
        assert_eq!(answers, vec![(step == 2).then_some(Abort::Gates); 5]);
    }
}

#[test]
fn the_wide_level_lists_the_sums_where_more_than_t_sign() {
    let mut d = Desk::under(4, WIDE, 1, "sums");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = block.reveal_request();
    assert_eq!(bound::reveal(&mut d.signers[0], &request[..HEAD + 6 * 64], M), Err(Abort::Malformed));
    // Another sum in the last attempt gives another node.
    let asked =
        |i: usize| [&request[..request.len() - 1], &[request[request.len() - 1] ^ (i == 0) as u8]].concat();
    let seeds = d.all(|i, s| bound::reveal(s, &asked(i), M)).expect("replies");
    assert!(!block.take_seeds(M, &seeds) && request.len() == HEAD + 5 * 64 + 2 * wire::cells_bytes(&group));
}

#[test]
fn each_value_reads_all_its_names() {
    let (a, b, k, l) = ([1; 64], [2; 64], [1; 32], [2; 32]);
    let apart = |x: &[Vec<u8>]| (0..x.len()).all(|i| (0..i).all(|j| x[i] != x[j]));
    assert_eq!(link(&k, &a, 0, 1), link(&k, &a, 1, 0));
    let links =
        [link(&k, &a, 0, 1), link(&l, &a, 0, 1), link(&k, &b, 0, 1), link(&k, &a, 0, 2), link(&k, &a, 2, 1)];
    let gates =
        [gate(&k, &a, 0, 1), gate(&l, &a, 0, 1), gate(&k, &b, 0, 1), gate(&k, &a, 1, 0), gate(&k, &a, 0, 2)];
    assert!(apart(&links.map(Vec::from)) && apart(&gates.map(Vec::from)));
    let pad = |g, set: &[usize], node, i, key| {
        let mut out = vec![0; 32];
        seal(g, set, node, i, key, &mut out);
        out
    };
    let (s, t) = ([0, 1], [0, 2]);
    let (one, two) =
        ([pad(&a, &s, &a, 0, &k), pad(&b, &s, &a, 0, &k)], [pad(&a, &t, &a, 0, &k), pad(&a, &s, &b, 0, &k)]);
    assert!(apart(&[one, two, [pad(&a, &s, &a, 1, &k), pad(&a, &s, &a, 0, &l)]].concat()));
    let starts =
        [first(&a, &k, &k), first(&b, &k, &k), first(&a, &l, &k), first(&a, &k, &l), first(&a, &k, &[])];
    let trunk = [
        next(&a, 1, &k, &k),
        next(&b, 1, &k, &k),
        next(&a, 2, &k, &k),
        next(&a, 1, &l, &k),
        next(&a, 1, &k, &l),
    ];
    let steps = [branch(&a, 3, &k), branch(&b, 3, &k), branch(&a, 4, &k), branch(&a, 3, &l), part(0, &k)];
    let bound = [
        revealed(&a, 0, &a, &a),
        revealed(&b, 0, &a, &a),
        revealed(&a, 1, &a, &a),
        revealed(&a, 0, &b, &a),
        part(1, &k),
    ];
    let last = [revealed(&a, 0, &a, &b), part(0, &l)];
    assert!(apart(&Vec::from_iter(
        [starts, trunk, steps, bound].concat().iter().chain(&last).map(|x| x.to_vec())
    )));
    // A string reads the task and the own key.
    let (group, mut keys) = common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128);
    let string = |key: &Key, blocks| {
        let request = Request::new(&group, &[0, 1], blocks);
        let task = Trunk::<Plain>::new(&request).expect("a task").1;
        Party::<Plain>::open(key, &request, &task, &BUILD, 0, &[1; 64]).expect("a start").1
    };
    let two = [string(&keys[0], 1), string(&keys[0], 2)];
    keys[0].pairs[0][0] ^= 1;
    assert!(apart(&[&two[..], &[string(&keys[0], 1)]].concat()));
}
