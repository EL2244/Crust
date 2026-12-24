//! Each rule of the signing steps, broken by the coordinator or a signer, beside a twin that keeps it. Five signers
//! on ML-DSA-87 with dealt coins, whose attempts all pass the window.
#[allow(dead_code)]
mod common;
use common::run::{self, Desk};
use glaze_joined::coordinator;
use glaze_joined::sign::{Abort, Approval};
use glaze_joined::wire;
use glaze_joined::wire::{HEAD, LINK};
use glaze_proof::Fp;

const M: &[u8] = b"a message";

/// The places in a request for Prove: sum, path, seeds and scores.
fn parts(d: &Desk) -> [usize; 4] {
    let sum = HEAD + 2;
    let path = sum + wire::cells_bytes(&d.group);
    let seeds = path + 64 * glaze_joined::blocks::depth(d.group.row.core.per_block);
    [sum, path, seeds, seeds + 32 * d.pool.set.len()]
}

/// The request with its scores changed.
fn rescored(d: &Desk, request: &[u8], change: impl Fn(&mut [Fp])) -> Vec<u8> {
    let at = parts(d)[3];
    let mut scores = wire::get_fps(&request[at..], d.pool.set.len()).expect("scores");
    change(&mut scores);
    [&request[..at], &wire::put_fps(&scores)].concat()
}

#[test]
fn each_step_runs_once_and_in_order() {
    let mut d = Desk::new(5, 2, 3, "order");
    let head = coordinator::commit_request(&d.pool, 0);
    let with = |n: usize| [&head[..], &vec![0; n]].concat();
    let no = Err(Abort::Coordinator);
    assert_eq!(run::reveal(&mut d.signers[0], &with(64), M), no);
    assert_eq!(d.signers[0].score(&with(128), &[1; 32]), no);
    assert_eq!(d.signers[0].answer(&head), no);
    let committed = d.commit(0);
    assert_eq!(d.signers[0].commit(&head, &[2; 32]), no, "a second Commit");
    assert_eq!(d.signers[0].score(&with(128), &[1; 32]), no);
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    assert_eq!(run::reveal(&mut d.signers[0], &block.reveal_request(), M), no, "a second Reveal");
    assert_eq!(run::reveal(&mut d.signers[0], &with(64), b"another"), no);
    d.score(&mut block, &request);
    assert_eq!(d.signers[0].score(&request, &[1; 32]), no, "a second Score on the same challenges");
    assert_eq!(d.signers[0].score(&with(128), &[1; 32]), no, "a second challenge on one nonce");
    let proofs = d.prove(&block.prove_request(0)).expect("proofs");
    assert_eq!(d.signers[0].prove(&block.prove_request(1), &[1; 32]), no, "a second leaf");
    assert_eq!(d.signers[0].prove(&block.prove_request(0), &[1; 32]), no);
    let each = block.answer_requests(&proofs).expect("requests");
    assert!(d.signers[0].answer(&each[0]).is_ok());
    assert_eq!(d.signers[0].answer(&each[0]), no, "a response asked twice");
    // A retired block takes no step, a head names its pool and a block of it, and lengths are exact.
    d.signers[0].retire(1).expect("a block");
    assert_eq!(d.signers[0].commit(&coordinator::commit_request(&pool, 1), &[3; 32]), no);
    assert_eq!(d.signers[0].retire(3), Err(Abort::Coordinator));
    assert_eq!(d.signers[0].commit(&coordinator::commit_request(&pool, 3), &[3; 32]), no);
    let mut head = coordinator::commit_request(&pool, 2);
    head[7] ^= 1;
    assert_eq!(d.signers[0].commit(&head, &[3; 32]), no);
    head[7] ^= 1;
    assert_eq!(d.signers[0].commit(&head[..11], &[3; 32]), Err(Abort::Malformed));
    assert_eq!(d.signers[0].commit(&[&head[..], &[0]].concat(), &[3; 32]), Err(Abort::Malformed));
    assert!(d.signers[0].commit(&head, &[3; 32]).is_ok());
}

#[test]
fn a_block_takes_a_set_of_the_size_of_its_row() {
    let mut d = Desk::new(5, 2, 1, "sizes");
    let (group, committed) = (d.group.clone(), d.commit(0));
    let sized = |members: usize| {
        let pool = glaze_joined::pool::Public { set: Vec::from_iter(0..members), ..d.pool.clone() };
        let replies = Vec::from_iter((0..members).map(|l| committed[l % 5].clone()));
        let opens = |x: &[Vec<u8>]| coordinator::Block::new(&group, &pool, 0, x).is_some();
        opens(&replies) || opens(&committed)
    };
    assert_eq!([0, 1, 4, 5, 6].map(sized), [false, false, false, true, false]);
    for replies in [committed[1..].to_vec(), [&committed[..], &committed[..1]].concat()] {
        assert!(coordinator::Block::new(&group, &d.pool, 0, &replies).is_none());
    }
}

#[test]
fn a_request_of_another_length_changes_nothing_before_answer() {
    let mut d = Desk::new(5, 2, 1, "lengths");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let bad = |r: &[u8]| [r[..r.len() - 1].to_vec(), [r, &[0]].concat()];
    for r in bad(&block.reveal_request()) {
        assert_eq!(run::reveal(&mut d.signers[1], &r, M), Err(Abort::Malformed));
    }
    let request = d.reveal(&mut block, M);
    for r in bad(&request) {
        assert_eq!(d.signers[1].score(&r, &[1; 32]), Err(Abort::Malformed));
    }
    d.score(&mut block, &request);
    let request = block.prove_request(0);
    let mut high = request.clone();
    let end = high.len();
    high[end - 1] |= 0x80;
    let mut past = request.clone();
    past[HEAD] = 2;
    for r in bad(&request).into_iter().chain([high]) {
        assert_eq!(d.signers[1].prove(&r, &[1; 32]), Err(Abort::Malformed));
    }
    assert_eq!(d.signers[1].prove(&past, &[1; 32]), Err(Abort::Coordinator));
    let proofs = d.prove(&request).expect("proofs");
    let each = block.answer_requests(&proofs).expect("requests");
    for (i, r) in bad(&each[1]).iter().enumerate() {
        assert_eq!(d.signers[1].answer(r), Err(if i == 0 { Abort::Malformed } else { Abort::Coordinator }));
    }
    assert_eq!(d.signers[2].answer(&each[2][..HEAD + 5 * LINK - 1]), Err(Abort::Malformed));
    assert_eq!(d.signers[4].answer(&[&each[4][..], &[0]].concat()), Err(Abort::Malformed));
    assert!(d.signers[3].answer(&each[3]).is_ok());
}

#[test]
fn a_challenge_that_is_not_the_pick_is_never_proved() {
    let mut d = Desk::new(5, 2, 3, "challenges");
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let find = |admissible: bool| {
        let test =
            |x: &[u8; 64]| glaze::steer::admissible(group.row.core.format, &wire::challenge(&group, x));
        (1..=255u8).map(|i| [i; 64]).find(|x| test(x) == admissible).expect("a string")
    };
    // Block 0: an admissible challenge of the coordinator's choice. Block 1: one that is not admissible. Block 2: none.
    for (b, sent) in [Some(find(true)), Some(find(false)), None].into_iter().enumerate() {
        let committed = d.commit(b);
        let mut block = coordinator::Block::new(&group, &pool, b, &committed).expect("sums");
        let mut request = d.reveal(&mut block, M);
        if let Some(sent) = sent {
            request[HEAD..HEAD + 64].copy_from_slice(&sent);
        }
        let scores = d.score(&mut block, &request);
        let zero = scores.iter().all(|s| wire::get_fps(s, 2).expect("scores")[0] == Fp::ZERO);
        assert_eq!(zero, b == 1, "only a void attempt scores zero");
        let mut call = block.prove_request(0);
        if b == 1 {
            // The other signers' scores are the coordinator's to name.
            let middle = group.follows.score.level + group.follows.score.window / 2;
            call = rescored(&d, &call, |s| s[4] = Fp::from_i64(middle));
        }
        let reply = d.signers[0].prove(&call, &[1; 32]);
        assert_eq!(reply.is_ok(), b == 2);
        assert!(b == 2 || reply == Err(Abort::Coordinator));
        // The block is spent, so the true pick of its other attempt is refused too.
        assert_eq!(d.signers[0].prove(&block.prove_request(1), &[1; 32]), Err(Abort::Coordinator));
    }
}

#[test]
fn a_call_must_bring_what_was_bound() {
    let mut d = Desk::new(5, 2, 2, "bound");
    let (group, pool, at) = (d.group.clone(), d.pool.clone(), parts(&d));
    let flip = |place: usize| {
        move |r: &[u8]| -> Vec<u8> {
            let mut r = r.to_vec();
            r[place] ^= 1;
            r
        }
    };
    // Each signer of a block meets one change, and the last one none.
    for b in 0..2 {
        let committed = d.commit(b);
        let mut block = coordinator::Block::new(&group, &pool, b, &committed).expect("sums");
        let request = d.reveal(&mut block, M);
        d.score(&mut block, &request);
        let call = block.prove_request(1);
        let (level, window) = (group.follows.score.level, group.follows.score.window);
        let (window, below) = (Fp::from_i64(window), Fp::from_i64((window + level) / 2));
        let changed = if b == 0 {
            let other = [&call[..at[0]], &block.prove_request(0)[at[0]..at[2]], &call[at[2]..]].concat();
            [flip(at[0] + 9)(&call), flip(at[1] + 3)(&call), flip(at[2] + 32 * 4)(&call), other]
        } else {
            let moved = rescored(&d, &call, |s| (s[0], s[4]) = (s[0] + Fp::ONE, s[4] - Fp::ONE));
            let swapped = rescored(&d, &call, |s| s.swap(1, 4));
            [moved, swapped, rescored(&d, &call, |s| s[4] += window), rescored(&d, &call, |s| s[4] -= below)]
        };
        for i in 0..4 {
            assert_eq!(d.signers[i].prove(&changed[i], &[1; 32]), Err(Abort::Coordinator), "{b} {i}");
        }
        assert!(d.signers[4].prove(&call, &[1; 32]).is_ok());
    }
}

#[test]
fn the_own_commitment_is_tested_at_the_call() {
    // The coordinator binds a list with a commitment of its own at place 0, and the sum that fits it.
    let mut d = Desk::new(5, 2, 1, "own");
    let (group, pool, mut committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let forged = [9u8; 32];
    let context = glaze_joined::toss::context(&pool.sid, 0, 0);
    committed[0][..64].copy_from_slice(&wire::pad_commit(&context, &forged));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let mut seeds = d.all(|s| run::reveal(s, &block.reveal_request(), M)).expect("seeds");
    assert!(!block.take_seeds(M, &seeds));
    seeds[0] = forged.to_vec();
    assert!(block.take_seeds(M, &seeds));
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    d.score(&mut block, &request);
    assert_eq!(d.signers[0].prove(&block.prove_request(0), &[1; 32]), Err(Abort::Coordinator));
    assert!(d.signers[1].prove(&block.prove_request(0), &[1; 32]).is_ok(), "only the owner can tell");
}

#[test]
fn no_answer_on_another_list_link_or_proof() {
    let mut d = Desk::new(5, 2, 3, "answer");
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let mut kept = Vec::new();
    for b in 0..3 {
        let committed = d.commit(b);
        let mut block = coordinator::Block::new(&group, &pool, b, &committed).expect("sums");
        let request = d.reveal(&mut block, M);
        d.score(&mut block, &request);
        let call = block.prove_request(0);
        // In block 0 signer 0 gets a list that is false at places 1 and 2, with the same sum.
        let false_list = rescored(&d, &call, |s| (s[1], s[2]) = (s[1] + Fp::ONE, s[2] - Fp::ONE));
        let proofs: Vec<Vec<u8>> = (0..5)
            .map(|i| d.signers[i].prove(if b == 0 && i == 0 { &false_list } else { &call }, &[1; 32]))
            .collect::<Result<_, _>>()
            .expect("proofs");
        let mut each = block.answer_requests(&proofs).expect("requests");
        let link = |i: usize| HEAD + LINK * i;
        let expected = match b {
            0 => {
                // Signer 1: its own share moved. Signer 2: a sum that misses the link. Signer 3: two shares swapped.
                each[1][link(1)] ^= 1;
                each[2][link(0)] ^= 1;
                let (first, second) =
                    (each[3][link(0)..link(1)].to_vec(), each[3][link(1)..link(2)].to_vec());
                each[3][link(0)..link(2)].copy_from_slice(&[second, first].concat());
                kept = proofs.clone();
                [Some(Abort::Proof), Some(Abort::Coordinator), Some(Abort::Nobody), Some(Abort::Proof), None]
            }
            1 => {
                // A proof of block 0 at place 3, with the true share of the link. Blocks 0 and 1 share a quartet.
                let mut mixed = proofs.clone();
                mixed[3] = kept[3].clone();
                assert_eq!(mixed[3][..LINK], proofs[3][..LINK]);
                each = block.answer_requests(&mixed).expect("requests");
                let p = Some(Abort::Proof);
                [p, p, p, None, p]
            }
            _ => {
                // Signer 0 lacks its last proof, signer 1 gets two in the other order, and signer 2 a changed path.
                let size = |r: &[u8], at: usize| 2 + u16::from_le_bytes([r[at], r[at + 1]]) as usize;
                let cut = each[0].len() - 2 - (proofs[1].len() - LINK);
                each[0].truncate(cut);
                let (r, at) = (each[1].clone(), link(5));
                let (one, two) = (at + size(&r, at), at + size(&r, at) + size(&r, at + size(&r, at)));
                each[1] = [&r[..at], &r[one..two], &r[at..one], &r[two..]].concat();
                each[2][link(5) + 2] ^= 1;
                // Signer 3 gets a first reply that is shorter than a path, under its true length.
                let r = each[3].clone();
                each[3] = [&r[..at], &[47, 0], &r[at + 2..at + 49], &r[at + size(&r, at)..]].concat();
                let mut short = proofs.clone();
                short[1].truncate(LINK - 1);
                assert!(
                    block.answer_requests(&short).is_none() && block.answer_requests(&proofs[1..]).is_none()
                );
                [Some(Abort::Malformed), Some(Abort::Proof), Some(Abort::Proof), Some(Abort::Proof), None]
            }
        };
        for i in 0..5 {
            assert_eq!(d.signers[i].answer(&each[i]).err(), expected[i], "{b} {i}");
        }
    }
}

#[test]
fn signers_that_approved_two_messages_release_nothing() {
    let mut d = Desk::new(5, 2, 1, "messages");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let mut other = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = block.reveal_request();
    let message = |i: usize| if i == 0 { &b"another"[..] } else { M };
    let seeds: Vec<Vec<u8>> =
        (0..5).map(|i| run::reveal(&mut d.signers[i], &request, message(i)).expect("a seed")).collect();
    assert!(block.take_seeds(M, &seeds) && other.take_seeds(message(0), &seeds));
    // Each signer gets the true picks for its own message, so each proves.
    let ours = block.score_request((0..2).map(|k| block.steer(k)).collect());
    let theirs = other.score_request((0..2).map(|k| other.steer(k)).collect());
    let request = |i: usize| if i == 0 { &theirs } else { &ours };
    let scores: Vec<Vec<u8>> =
        (0..5).map(|i| d.signers[i].score(request(i), &[1; 32]).expect("scores")).collect();
    assert!(block.take_scores(&scores));
    let proofs = d.prove(&block.prove_request(0)).expect("proofs");
    let each = block.answer_requests(&proofs).expect("requests");
    for i in 0..5 {
        assert_eq!(d.signers[i].answer(&each[i]), Err(Abort::Proof));
    }
}

#[test]
fn with_more_signers_than_t_lists_that_differ_leave_the_masks_on() {
    // Five signers and T = 3: signer 0 checks places 4 and 3 alone, so it passes a list that is false at 1 and 2.
    let mut d = Desk::new(3, 2, 6, "labels");
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let mut signed = [0, 0];
    for b in 0..6 {
        let committed = d.commit(b);
        let mut block = coordinator::Block::new(&group, &pool, b, &committed).expect("sums");
        let request = d.reveal(&mut block, M);
        d.score(&mut block, &request);
        let call = block.prove_request(0);
        let false_list = rescored(&d, &call, |s| (s[1], s[2]) = (s[1] + Fp::ONE, s[2] - Fp::ONE));
        let proofs: Vec<Vec<u8>> = (0..5)
            .map(|i| d.signers[i].prove(if b % 4 == 1 && i == 0 { &false_list } else { &call }, &[1; 32]))
            .collect::<Result<_, _>>()
            .expect("proofs");
        let mut each = block.answer_requests(&proofs).expect("requests");
        assert_eq!(each[0].len(), HEAD + 5 * LINK + 4 + proofs[3].len() + proofs[4].len() - 2 * LINK);
        if b % 4 == 3 {
            // The same with two shares of the link.
            let (first, second) = (HEAD + LINK, HEAD + 2 * LINK);
            let swapped = [&each[0][second..second + LINK], &each[0][first..second]].concat();
            each[0][first..second + LINK].copy_from_slice(&swapped);
        }
        let responses: Vec<Vec<u8>> =
            (0..5).map(|i| d.signers[i].answer(&each[i]).expect("an answer")).collect();
        if let Some(sig) = block.combine(0, &responses) {
            harness::stock::assert_verifies(&group.public.pk, &[], M, &sig);
            signed[b % 2] += 1;
        }
    }
    assert!(signed[0] >= 2 && signed[1] == 0, "{signed:?}");
}

#[test]
fn a_false_score_gets_no_answer() {
    for units in [0i64, 1 << 33, -(1 << 33)] {
        let refused = (units != 0).then_some(Abort::Proof);
        assert_eq!(Desk::new(5, 2, 1, "cheat").cheated(units), [refused; 4]);
    }
}

#[test]
fn an_approval_serves_its_own_key_and_set() {
    let mut d = Desk::new(5, 2, 1, "approval");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let request = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums").reveal_request();
    let mut reveal = |key, set| d.signers[0].reveal(&request, &Approval { key, set, message: M });
    assert_eq!(reveal(&[0; 64], &pool.set), Err(Abort::Key));
    assert_eq!(reveal(&group.digest, &pool.set[..4]), Err(Abort::Key));
    assert_eq!(reveal(&group.digest, &[0, 1, 2, 3, 4, 5]), Err(Abort::Key));
    assert_eq!(reveal(&group.digest, &[0, 1, 2, 3, 5]), Err(Abort::Key));
    assert_eq!(reveal(&group.digest, &[4, 3, 2, 1, 0]), Err(Abort::Key));
    assert!(reveal(&group.digest, &pool.set).is_ok());
}

#[test]
fn the_window_holds_its_lower_end_and_not_its_upper() {
    let mut d = Desk::new(5, 2, 1, "edges");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    d.score(&mut block, &request);
    let (level, window) = (group.follows.score.level, group.follows.score.window);
    for (i, sum) in [level - 1, level, level + window - 1, level + window].into_iter().enumerate() {
        let fit = |s: &mut [Fp]| s[4] = Fp::from_i64(sum) - s[0] - s[1] - s[2] - s[3];
        let call = rescored(&d, &block.prove_request(0), fit);
        let reply = d.signers[i].prove(&call, &[1; 32]);
        assert_eq!(reply.err(), (i % 3 == 0).then_some(Abort::Coordinator), "{i}");
        assert_eq!(wire::in_window(&group, &[Fp::from_i64(sum)]), i % 3 != 0);
    }
}

#[test]
fn a_pool_serves_its_own_party_key_and_row() {
    let (group, keys) = run::small(5, 2, 0);
    let pools =
        |label: u8| glaze_joined::pool::dealt(&group, &keys, 1, &[label; 32], &|_| {}).expect("a pool").0;
    let (mut one, mut two, mut three, mut four) = (pools(1), pools(2), pools(3), pools(4));
    let signer = |g, seed, i: usize| glaze_joined::sign::Signer::new(g, run::small(5, 2, seed).1.remove(i));
    assert_eq!(signer(group.clone(), 0, 0).take(one.remove(1)), Err(Abort::Key), "another party's");
    let (other, _) = run::small(5, 2, 1);
    assert_eq!(signer(other.clone(), 1, 0).take(two.remove(0)), Err(Abort::Key), "another key's");
    assert_eq!(signer(other, 0, 1).take(two.remove(0)), Err(Abort::Key), "another group's");
    assert_eq!(signer(run::small(5, 3, 0).0, 0, 0).take(three.remove(0)), Err(Abort::Key), "other blocks");
    let mut renamed = std::sync::Arc::into_inner(run::small(5, 2, 0).0).expect("one owner");
    renamed.name[64] ^= 1;
    assert_eq!(signer(renamed.into(), 0, 1).take(three.remove(0)), Err(Abort::Key), "another file's");
    let mut moved = run::small(5, 2, 0).1.remove(1);
    moved.set.swap(3, 4);
    let refused = glaze_joined::sign::Signer::new(group.clone(), moved).take(four.remove(1));
    assert_eq!(refused, Err(Abort::Key), "another set's");
    let mut s = signer(group.clone(), 0, 0);
    assert_eq!(s.commit(&[0; HEAD], &[1; 32]), Err(Abort::Coordinator), "no pool");
    assert_eq!(s.take(four.remove(0)), Ok(()));
    assert_eq!(s.take(pools(4).remove(0)), Err(Abort::Key), "the name of the last pool");
    assert!(s.held(0).is_some(), "a refusal keeps the pool that is held");
    assert_eq!(s.take(pools(5).remove(0)), Ok(()));
}

#[test]
fn fresh_bytes_of_zero_are_refused_and_the_state_stays() {
    let mut d = Desk::new(5, 2, 1, "zero");
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let request = coordinator::commit_request(&pool, 0);
    assert_eq!(d.all(|s| s.commit(&request, &[0; 32])), Err(Abort::Bytes));
    let mut block = coordinator::Block::new(&group, &pool, 0, &d.commit(0)).expect("a block");
    let request = d.reveal(&mut block, M);
    assert_eq!(d.all(|s| s.score(&request, &[0; 32])), Err(Abort::Bytes));
    d.score(&mut block, &request);
    let request = block.prove_request(0);
    assert_eq!(d.all(|s| s.prove(&request, &[0; 32])), Err(Abort::Bytes));
    assert!(d.prove(&request).is_ok());
}

/// After Reveal the coordinator changes the seed of one member, with its commitment, and scores on the matching picks.
#[test]
fn a_seed_chosen_after_reveal_gets_no_proof() {
    for changed in [false, true] {
        let mut d = Desk::new(5, 2, 1, "bound");
        let (group, pool, mut committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
        let first = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
        let mut seeds = d.all(|s| run::reveal(s, &first.reveal_request(), M)).expect("seeds");
        if changed {
            let context = glaze_joined::toss::context(&pool.sid, 4, 0);
            committed[4][..64].copy_from_slice(&wire::pad_commit(&context, &[9; 32]));
            seeds[4] = vec![9; 32];
        }
        let mut second = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
        assert!(second.take_seeds(M, &seeds));
        let request = second.score_request((0..2).map(|k| second.steer(k)).collect());
        d.score(&mut second, &request);
        assert_eq!(d.signers[0].prove(&second.prove_request(0), &[1; 32]).is_err(), changed);
    }
}

#[test]
fn the_coordinator_refuses_malformed_replies() {
    let mut d = Desk::new(5, 2, 1, "replies");
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let cut = |r: &[Vec<u8>]| [&r[..4], &[r[4][1..].to_vec()]].concat();
    assert!(coordinator::Block::new(&group, &pool, 0, &cut(&committed)).is_none());
    assert!(coordinator::Block::new(&group, &pool, 0, &committed[..4]).is_none());
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let seeds = d.all(|s| run::reveal(s, &block.reveal_request(), M)).expect("seeds");
    assert!(
        !block.take_seeds(M, &cut(&seeds))
            && !block.take_seeds(M, &seeds[..4])
            && !block.take_seeds(M, &[&seeds[..], &seeds[..1]].concat())
            && block.steer(0).is_none()
            && block.take_seeds(M, &seeds)
    );
    assert!(!block.take_scores(&vec![wire::put_fps(&[Fp::ZERO; 2]); 5]), "scores before their request");
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    let scores = d.all(|s| s.score(&request, &[1; 32])).expect("scores");
    assert!(!block.take_scores(&scores[..4]) && block.call().is_none() && block.prove_request(0).is_empty());
    assert!(
        !block.take_scores(&cut(&scores)) && !block.take_scores(&scores[..4]) && block.take_scores(&scores)
    );
    assert!(block.steer(2).is_none() && block.prove_request(2).is_empty());
    assert_eq!(block.passing(), [0, 1]);
    let k = block.call().expect("a call");
    let score = |k| block.steer(k).expect("a pick").score;
    assert!(score(k) <= score(1 - k));
    let proofs = d.prove(&block.prove_request(k)).expect("proofs");
    assert!(block.answer_requests(&proofs[..4]).is_none());
    let each = block.answer_requests(&proofs).expect("requests");
    let mut responses: Vec<Vec<u8>> =
        (0..5).map(|i| d.signers[i].answer(&each[i]).expect("an answer")).collect();
    assert!(block.combine(k, &responses).is_some());
    assert!(block.combine(1 - k, &responses).is_none() && block.combine(k, &cut(&responses)).is_none());
    assert!(block.combine(k, &responses[..4]).is_none());
    let mut zero = Vec::new();
    wire::pack_bits(&[0; 7 * 256], 20, &mut zero);
    assert!(block.combine(k, &[&responses[..], &[zero]].concat()).is_none());
    // A value of p or more is refused, though it is the same residue.
    let mut values = wire::unpack_bits(&responses[0], 20, 7 * 256).expect("values");
    let (mine, theirs) = (values[0], wire::unpack_bits(&responses[1], 20, 7 * 256).expect("values"));
    let mut moved = theirs.clone();
    moved[0] = (theirs[0] + mine) % glaze_joined::rows::RESPONSE_PRIME as u32;
    responses[1].clear();
    wire::pack_bits(&moved, 20, &mut responses[1]);
    for (value, passes) in [(0, true), (glaze_joined::rows::RESPONSE_PRIME as u32, false)] {
        values[0] = value;
        responses[0].clear();
        wire::pack_bits(&values, 20, &mut responses[0]);
        assert_eq!(block.combine(k, &responses).is_some(), passes);
    }
}

#[test]
fn a_closed_block_keeps_no_seed_latent_or_share() {
    // Blocks 0 and 1 share the first quartet, and block 2 has the second.
    let mut d = Desk::new(5, 2, 3, "closed");
    let gone = |d: &Desk| {
        let view = d.signers[0].held(0).expect("a pool").0;
        let quartet = |q: usize| (view.e[4 * q..4 * q + 4] == [Fp::ZERO; 4], view.mu[q] == [Fp::ZERO; 4]);
        let closed =
            |b: usize| (view.seeds[b] == [0; 32]).then(|| assert!(view.caps[b].is_empty())).is_some();
        ([0, 1, 2].map(closed), [quartet(0), quartet(1)])
    };
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    assert!(d.signers[0].held(0).expect("a pool").1);
    d.score(&mut block, &request);
    assert!(!d.signers[0].held(0).expect("a pool").1, "Score wipes the latents");
    let (kept, wiped) = ((false, false), (true, true));
    assert_eq!(gone(&d), ([false; 3], [kept; 2]));
    d.prove(&block.prove_request(0)).expect("proofs");
    assert_eq!(gone(&d), ([true, false, false], [kept; 2]));
    d.signers[0].retire(2).expect("a block");
    assert_eq!(gone(&d), ([true, false, true], [kept, wiped]));
    d.signers[0].retire(1).expect("a block");
    assert_eq!(gone(&d), ([true; 3], [wiped; 2]));
    // A quartet stays while its first block is open.
    let mut d = Desk::new(5, 2, 3, "closed");
    d.signers[0].retire(1).expect("a block");
    assert_eq!(gone(&d), ([false, true, false], [kept; 2]));
}
