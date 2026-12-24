//! The order of the steps of a block, and the tests of step 8.
use crate::common::host::Ask;
use crate::common::play::{self, Play, refusals, sent};
use crate::{both, common};
use glaze_joined::wire;
use glaze_lasting::coordinator::{Block, commit_request};
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_proof::Fp;

const STATE: Option<Abort> = Some(Abort::State);
const FORM: Option<Abort> = Some(Abort::Form);

fn longer(request: &[u8]) -> Vec<u8> {
    [request, &[0]].concat()
}

fn flipped(request: &[u8], at: usize) -> Vec<u8> {
    let mut out = request.to_vec();
    out[at] ^= 1;
    out
}

#[test]
fn a_request_out_of_turn_or_form_changes_nothing() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 2, 2, 2);
        p.upto(p.request.seeded());
        let parts = p.parts();
        let commit = commit_request(&parts.1, 0);
        assert_eq!((p.one(0, Ask::Commit, &commit).err(), p.hosts[0].signer.retire(0).err()), (STATE, STATE));
        p.upto(p.request.seeded() + 1);
        // Each step refuses a short head, the name of another pool, a block outside it and every other state.
        let others = |p: &mut Play, due: Ask, request: &[u8]| {
            assert_eq!(p.one(0, due, &request[..11]).err(), FORM);
            assert_eq!(p.one(0, due, &flipped(request, 7)).err(), STATE);
            assert_eq!(p.one(0, due, &flipped(request, 9)).err(), STATE);
            // Block 1 is fresh, and block 2 does not exist.
            for b in [1u8, 2].into_iter().skip((due == Ask::Commit) as usize) {
                assert_eq!(p.one(0, due, &[&request[..8], &[b], &request[9..]].concat()).err(), STATE);
            }
        };
        let blank = |p: &mut Play, ask, request: &[u8]| {
            p.hosts[0].block(ask, request, &[0; 32]).map_err(play::why).err()
        };
        p.approve(b"m");
        others(&mut p, Ask::Commit, &commit);
        assert_eq!(p.one(0, Ask::Commit, &longer(&commit)).err(), FORM);
        assert_eq!(blank(&mut p, Ask::Commit, &commit), Some(Abort::Bytes));
        let cells = sent(p.ask(Ask::Commit, std::slice::from_ref(&commit)));
        assert_eq!(p.one(0, Ask::Commit, &commit).err(), STATE);
        let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
        let reveal = block.reveal_request();
        others(&mut p, Ask::Reveal, &reveal);
        assert_eq!(p.one(0, Ask::Reveal, &longer(&reveal)).err(), FORM);
        for (key, set) in [([0; 64], &parts.1.set[..]), (parts.0.digest, &parts.1.set[1..])] {
            p.hosts[0].approve(&key, set, b"m");
            assert_eq!(p.one(0, Ask::Reveal, &reveal).err(), Some(Abort::Task));
        }
        p.approve(b"m");
        assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, std::slice::from_ref(&reveal)))));
        assert_eq!(p.one(0, Ask::Reveal, &reveal).err(), STATE);
        let score = block.score_request((0..2).map(|k| block.steer(k)).collect());
        others(&mut p, Ask::Score, &score);
        assert_eq!(p.one(0, Ask::Score, &longer(&score)).err(), FORM);
        assert_eq!(blank(&mut p, Ask::Score, &score), Some(Abort::Bytes));
        assert!(block.take_scores(&sent(p.ask(Ask::Score, std::slice::from_ref(&score)))));
        assert_eq!(p.one(0, Ask::Score, &score).err(), STATE);
        // Step 8 waits for the reply to the last round.
        p.upto(p.request.rounds() - 1);
        assert_eq!(
            (p.one(0, Ask::Prove, &block.prove_request(0, 0)).err(), block.call(&p.hub)),
            (STATE, None)
        );
        p.ready();
        let k = block.call(&p.hub).expect("a call");
        let prove = block.prove_request(k, 1);
        others(&mut p, Ask::Prove, &prove);
        assert_eq!(p.one(0, Ask::Prove, &longer(&prove)).err(), FORM);
        assert_eq!(blank(&mut p, Ask::Prove, &prove), Some(Abort::Bytes));
        assert_eq!(p.one(0, Ask::Prove, &block.prove_request(k, 2)).err(), STATE);
        assert_eq!(p.one(0, Ask::Prove, &[&prove[..12], &[2], &prove[13..]].concat()).err(), STATE);
        let mut over = prove.clone();
        let end = over.len() - 2;
        over[end - 12..end - 1].fill(0xff);
        assert_eq!(p.one(0, Ask::Prove, &over).err(), FORM);
        let h = &mut p.hosts[0];
        let other = if kind.tossed() {
            h.signer.prove(&h.loaded, &prove, &[7; 32])
        } else {
            h.signer.fix(&h.loaded, &prove, &[7; 32])
        };
        assert_eq!(other.err(), Some(Abort::Task));
        for ask in [Ask::Weigh, Ask::Open, Ask::Answer] {
            assert_eq!(p.one(0, ask, &prove).err(), STATE);
        }
        let proved = sent(p.ask(Ask::Prove, std::slice::from_ref(&prove)));
        assert_eq!(p.one(0, Ask::Prove, &block.prove_request(k, 0)).err(), STATE);
        let weigh = block.weigh_request(&p.hub, &proved).expect("a request");
        others(&mut p, Ask::Weigh, &weigh);
        let h = &mut p.hosts[0];
        let other =
            if kind.tossed() { h.signer.weigh(&h.loaded, &weigh) } else { h.signer.call(&h.loaded, &weigh) };
        assert_eq!(
            (other.err(), p.one(0, Ask::Open, &weigh).err(), p.one(0, Ask::Answer, &weigh).err()),
            (STATE, STATE, STATE)
        );
        let mut replies = sent(p.ask(Ask::Weigh, std::slice::from_ref(&weigh)));
        assert_eq!(p.one(0, Ask::Weigh, &weigh).err(), STATE);
        if kind.tossed() {
            let open = block.open_request(&replies).expect("a request");
            others(&mut p, Ask::Open, &open);
            assert_eq!(p.one(0, Ask::Answer, &open).err(), STATE);
            replies = sent(p.ask(Ask::Open, std::slice::from_ref(&open)));
            assert_eq!(p.one(0, Ask::Open, &open).err(), STATE);
        }
        let each = block.answer_requests(&p.hub, &replies).expect("requests");
        others(&mut p, Ask::Answer, &each[0]);
        let responses = sent(p.ask(Ask::Answer, &each));
        assert_eq!(refusals(&p.ask(Ask::Answer, &each)), [STATE; 5]);
        let signature = block.combine(k, &responses).expect("a signature");
        harness::stock::assert_verifies(&parts.0.public.pk, &[], b"m", &signature);
        // A group serves one call, and a block outside the pool cannot be retired.
        let mut next = p.scored(&parts, 1);
        let k = next.call(&p.hub).expect("a call");
        assert_eq!(refusals(&p.ask(Ask::Prove, &[next.prove_request(k, 1)])), [STATE; 5]);
        assert_eq!(refusals(&p.called(&mut next, 0)), [None; 5]);
        assert_eq!((p.hosts[0].signer.retire(2).err(), p.pooled()), (STATE, vec![true; 5]));
    });
}

#[test]
fn a_retired_block_takes_no_step() {
    let mut p = Play::new(glaze_joined::form::Form::PLAIN, 5, 1, 2, 1);
    p.ready();
    let parts = p.parts();
    let block = p.scored(&parts, 0);
    (0..2).for_each(|b| p.hosts[0].signer.retire(b).expect("a block"));
    assert_eq!(p.one(0, Ask::Prove, &block.prove_request(0, 0)).err(), STATE);
    assert_eq!(p.one(0, Ask::Commit, &commit_request(&parts.1, 1)).err(), STATE);
    p.hosts[1].signer.end();
    assert_eq!(p.one(1, Ask::Prove, &block.prove_request(0, 0)).err(), STATE);
    assert!(p.one(2, Ask::Prove, &block.prove_request(0, 0)).is_ok());
}

#[test]
fn a_failed_test_of_step_8_spends_block_and_group() {
    both(|kind| {
        let mut p = Play::new(kind, 5, 2, 9, 9);
        p.ready();
        let parts = p.parts();
        let (sum, hash) = (wire::cells_bytes(&parts.0), wire::hash_bytes(&parts.0));
        let (path, seeds) = (14 + sum, 14 + sum + 64);
        // The padded sum, the path, the own seed, another seed and the own score, at party 0.
        for (b, at) in [14, path, seeds, seeds + 64, seeds + 160].into_iter().enumerate() {
            let block = p.scored(&parts, b);
            let request = block.prove_request(block.call(&p.hub).expect("a call"), b);
            assert_eq!(p.one(0, Ask::Prove, &flipped(&request, at)).err(), STATE);
            assert_eq!(p.one(0, Ask::Prove, &request).err(), STATE);
            assert!(p.one(1, Ask::Prove, &request).is_ok());
        }
        // A void attempt, the challenge of another attempt, and another message than the coordinator steered.
        for b in 5..8 {
            let cells = sent(p.ask(Ask::Commit, &[commit_request(&parts.1, b)]));
            let mut block = Block::new(&parts.0, &parts.1, b, &cells).expect("cells");
            p.approve(b"m");
            p.hosts[0].approve(&parts.0.digest, &parts.1.set, if b == 7 { b"n" } else { b"m" });
            assert!(block.take_seeds(b"m", &sent(p.ask(Ask::Reveal, &[block.reveal_request()]))));
            let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
            let mut each = vec![request; 5];
            match b {
                5 => each[0][12..12 + hash].copy_from_slice(&void(&parts.0)),
                6 => each[0].copy_within(12 + hash.., 12),
                _ => {}
            }
            let scores = sent(p.ask(Ask::Score, &each));
            assert!(block.take_scores(&scores) && block.passing(&p.hub) == [0, 1]);
            assert_eq!(wire::get_fps(&scores[0], 2).expect("scores")[0] == Fp::ZERO, b == 5);
            assert_eq!(
                refusals(&p.ask(Ask::Prove, &[block.prove_request(0, b)])),
                [STATE, None, None, None, None]
            );
        }
        let block = p.scored(&parts, 8);
        for group in 0..9 {
            assert_eq!(
                p.one(0, Ask::Prove, &block.prove_request(0, group)).err(),
                if group < 8 { STATE } else { None }
            );
        }
    });
}

#[test]
fn a_key_vector_that_is_too_long_for_its_pad_gives_no_score() {
    both(|kind| {
        let (group, mut keys) = play::keys(kind, 5, 1, true);
        keys[0].tested.kappa[0] = glaze_lasting::relation::BOUNDS[0];
        let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
        let hosts = common::hosts(&group, common::dealt(common::SMALL, &members, &[3; 32]), keys);
        let mut p = Play::on((group, hosts), 1, 1);
        p.ready();
        let parts = p.parts();
        let request = p.revealed(&parts, 0).1;
        let said = p.ask(Ask::Score, std::slice::from_ref(&request));
        assert_eq!(refusals(&said), [Some(Abort::Nobody), None, None, None, None]);
        let again = p.one(0, Ask::Score, &request).err();
        assert_eq!((again, p.hosts[0].signer.block_view(0).0), (STATE, [0; 32]));
    });
}

/// A commitment hash whose challenge is not admissible.
fn void(g: &glaze_joined::keys::Group) -> Vec<u8> {
    let hash = |x: u64| harness::seed::fixed::<64>("void", x)[..wire::hash_bytes(g)].to_vec();
    let refused = |c: &Vec<u8>| !glaze::steer::admissible(g.row.core.format, &wire::challenge(g, c));
    (0..).map(hash).find(refused).expect("a hash")
}

#[test]
fn own_cells_stay_under_the_own_seed() {
    // The coordinator drops the cells of party 0 and puts in those of a seed of its own.
    let mut p = Play::new(glaze_joined::form::Form::PLAIN, 5, 1, 1, 1);
    p.ready();
    let parts = p.parts();
    let mut cells = sent(p.ask(Ask::Commit, &[commit_request(&parts.1, 0)]));
    let context = glaze_joined::toss::context(&parts.1.sid, 0, 0);
    cells[0][..64].copy_from_slice(&wire::pad_commit(&context, &[4; 32]));
    let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
    p.approve(b"m");
    let mut seeds = sent(p.ask(Ask::Reveal, &[block.reveal_request()]));
    seeds[0] = vec![4; 32];
    assert!(block.take_seeds(b"m", &seeds));
    let request = block.score_request(vec![block.steer(0)]);
    assert!(block.take_scores(&sent(p.ask(Ask::Score, &[request]))));
    assert_eq!(refusals(&p.ask(Ask::Prove, &[block.prove_request(0, 0)])), [STATE, None, None, None, None]);
}

#[test]
fn the_window_reads_the_last_opening_and_all_scores() {
    both(|kind| {
        let mut p = Play::on(play::hosts(kind, 5, 1, false), 10, 10);
        p.ready();
        let (parts, mut seen) = (p.parts(), [0; 2]);
        for b in 0..10 {
            let block = p.scored(&parts, b);
            let passes = block.passing(&p.hub) == [0];
            let said = p.one(b % 5, Ask::Prove, &block.prove_request(0, b)).err();
            assert_eq!(said, if passes { None } else { STATE });
            seen[passes as usize] += 1;
        }
        assert!(seen[0] > 0 && seen[1] > 0, "{seen:?}");
    });
}

#[test]
fn a_set_of_another_size_opens_no_block() {
    let mut p = Play::new(glaze_joined::form::Form::PLAIN, 5, 1, 1, 1);
    p.ready();
    let (group, mut public) = p.parts();
    let mut cells = sent(p.ask(Ask::Commit, &[commit_request(&public, 0)]));
    assert!(Block::new(&group, &public, 0, &cells).is_some());
    public.set.pop();
    cells.pop();
    assert!(Block::new(&group, &public, 0, &cells).is_none());
}
