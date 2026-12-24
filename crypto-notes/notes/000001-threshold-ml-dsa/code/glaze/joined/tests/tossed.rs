//! The tossed form: signatures, the order of its steps, and each of its rules beside a run that passes.
#[allow(dead_code)]
mod common;
use common::keys::{Listed, REDUCED, quick_in};
use common::run::{self, Desk};
use glaze::draw::Draw;
use glaze_joined::blocks::verified;
use glaze_joined::coordinator::Block;
use glaze_joined::form::Form;
use glaze_joined::keys::{self, List, Load};
use glaze_joined::pool::{self, Request};
use glaze_joined::sign::{Abort, Signer};
use glaze_joined::tossed::{self, OPENING, SHORT};
use glaze_joined::wire::{self, HEAD, LINK};
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use moulin_mpc::error::Abort as Stop;
use std::sync::Arc;

const M: &[u8] = b"a message";

fn desk(t: usize, blocks: usize, label: &str) -> Desk {
    Desk::formed(Form::TOSSED, t, 2, blocks, label)
}

/// Runs block b up to the request for Fix, and hands the block to the test.
fn scored<T>(d: &mut Desk, b: usize, test: impl FnOnce(&mut Desk, &Block, Vec<u8>) -> T) -> T {
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(b));
    let mut block = Block::new(&group, &pool, b, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    d.score(&mut block, &request);
    let k = block.call().expect("a call");
    let call = block.prove_request(k);
    test(d, &block, call)
}

fn fix(d: &mut Desk, call: &[u8]) -> Vec<Vec<u8>> {
    d.all(|s| s.fix(call, &[9; 32])).expect("strings")
}

fn each(
    d: &mut Desk,
    requests: &[Vec<u8>],
    step: fn(&mut Signer, &[u8]) -> Result<Vec<u8>, Abort>,
) -> Vec<Option<Abort>> {
    d.signers.iter_mut().zip(requests).map(|(s, r)| step(s, r).err()).collect()
}

#[test]
fn stock_verifiers_accept_in_both_formats_and_on_both_engines() {
    for (row, threads) in [(207, 1), (211, 4), (223, 4)] {
        let (group, keys) = quick_in(Form::TOSSED, row, 3, threads);
        let mut meter = Meter::new(keys.len());
        run::short(&mut meter, &group, keys, Seeds::Fixed("glaze-tossed/short")).expect("a signature");
        assert_eq!(meter.of(Phase::Online).rounds % 6, 0);
    }
    let (group, keys) = run::small_in(Form::TOSSED, 3, 2, 0);
    run::short(&mut Meter::new(5), &group, keys, Seeds::Fixed("glaze-tossed/fewer"))
        .expect("two verifiers each");
    let (group, keys) = quick_in(Form::TOSSED, run::SMALL, 0, 1);
    run::whole::<Plain>(&mut Meter::new(5), &group, keys, 3, Seeds::Fixed("glaze-tossed/plain"))
        .expect("plain");
    let (group, keys) = quick_in(Form::TOSSED, run::SMALL, 0, 1);
    run::whole::<Lattice>(&mut Meter::new(5), &group, keys, 3, Seeds::Fixed("glaze-tossed/ring"))
        .expect("ring");
}

#[test]
fn the_forms_do_not_mix() {
    let mut d = desk(5, 1, "mix");
    scored(&mut d, 0, |d, _, call| {
        assert_eq!(d.signers[0].prove(&call, &[9; 32]), Err(Abort::Key));
        assert_eq!(d.signers[0].fix(&call, &[9; 32]).map(|r| r.len()), Ok(LINK + SHORT));
    });
    let mut plain = Desk::new(5, 2, 1, "mix");
    scored(&mut plain, 0, |d, _, call| {
        assert_eq!(d.signers[0].fix(&call, &[9; 32]), Err(Abort::Key));
        assert!(d.signers[0].prove(&call, &[9; 32]).is_ok());
        let request = [&call[..HEAD], &[0; 5 * (LINK + SHORT)]].concat();
        assert_eq!(d.signers[0].call(&request), Err(Abort::Coordinator));
    });
    // An entry of a plain deal loads under no tossed list.
    let (key, list) = (Listed::passing(&[run::SMALL], 0, 1), List::formed(Form::TOSSED, &[run::SMALL], &[]));
    let (g, list) = (glaze::session::key_name(&key.public()), list.expect("a list"));
    let entry = || key.entries(run::SMALL).expect("entries").remove(0);
    assert_eq!(keys::load(&g, &list, entry()).err(), Some(Load::Unlisted));
    assert_eq!(keys::checked(&g, &list, entry()).err(), Some(Load::Unlisted));
    assert!(keys::checked(&g, &key.list, entry()).is_ok());
    // With the form changed in the entry the digest fails, and the plain list refuses it.
    let named = || {
        let mut e = entry();
        e.form = Form::TOSSED;
        e
    };
    assert_eq!(keys::load(&g, &list, named()).err(), Some(Load::Damaged));
    assert_eq!(keys::checked(&g, &key.list, named()).err(), Some(Load::Unlisted));
    // A pool of one form serves no signer of the other, and a key starts no pool of the other.
    let under = |form| {
        let mut one = Listed::passing(&[run::SMALL], 0, 1).under_reduced();
        one.list = List::formed(form, &[run::SMALL], &[31]).expect("a list");
        let group = one.group(run::SMALL, REDUCED, one.assumed(run::SMALL, REDUCED)).expect("a group");
        (Arc::new(group), one)
    };
    let both = [under(Form::TOSSED), under(Form::PLAIN)];
    assert!(both[0].0.digest == both[1].0.digest && both[0].0.name != both[1].0.name);
    for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        let pool =
            |keys: usize| pool::dealt(&both[a].0, &both[keys].1.keys(run::SMALL), 1, &[1; 32], &|_| {});
        assert_eq!(pool(b).is_ok(), a == b);
        let ready = || pool(a).expect("a pool").0.remove(0);
        let take = |group: usize| {
            Signer::new(both[group].0.clone(), both[b].1.keys(run::SMALL).remove(0)).take(ready())
        };
        assert_eq!([take(a).err(), take(b).err()], [(a != b).then_some(Abort::Key); 2]);
    }
}

#[test]
fn each_step_runs_once_and_in_order() {
    let mut d = desk(5, 1, "order");
    scored(&mut d, 0, |d, block, call| {
        let sized = |n: usize| [&call[..HEAD], &vec![0; n]].concat();
        let (early_call, early_open) = (sized(5 * (LINK + SHORT)), sized(5 * OPENING));
        let refuses = |s: &mut Signer, but: usize| {
            let c = Err(Abort::Coordinator);
            assert!(but == 0 || s.fix(&call, &[9; 32]) == c);
            assert!(but == 1 || s.call(&early_call) == c);
            assert!(but == 2 || s.open(&early_open) == c);
            assert!(but == 3 || s.answer(&call[..HEAD]) == c);
        };
        refuses(&mut d.signers[0], 0);
        assert_eq!(d.signers[0].fix(&call, &[0; 32]), Err(Abort::Bytes));
        assert_eq!(d.signers[0].fix(&call[..call.len() - 1], &[9; 32]), Err(Abort::Malformed));
        let fixed = fix(d, &call);
        let request = block.call_request(&fixed).expect("a request");
        assert!(
            block.call_request(&fixed[1..]).is_none() && block.open_request(&vec![vec![0; 80]; 4]).is_none()
        );
        assert!(block.opened_requests(&vec![vec![0; 1 << 16]; 5]).is_none());
        refuses(&mut d.signers[0], 1);
        assert_eq!(d.signers[0].call(&[&request[..], &[0]].concat()), Err(Abort::Malformed));
        let request = block.open_request(&d.all(|s| s.call(&request)).expect("secrets")).expect("a request");
        refuses(&mut d.signers[0], 2);
        assert_eq!(d.signers[0].open(&request[..request.len() - 1]), Err(Abort::Malformed));
        let proofs = d.all(|s| s.open(&request)).expect("proofs");
        refuses(&mut d.signers[0], 3);
        assert!(proofs.iter().all(|p| p.len() > 48 + 12_094 && p.len() <= 48 + 16_702));
        let requests = block.opened_requests(&proofs).expect("requests");
        assert_eq!(each(d, &requests, Signer::answer), [None; 5]);
        refuses(&mut d.signers[0], 4);
        assert!(block.call_request(&proofs).is_none() && block.open_request(&proofs).is_none());
        assert!(block.opened_requests(&proofs[1..]).is_none() && block.call_request(&proofs[1..]).is_none());
    });
}

#[test]
fn a_secret_opens_only_on_a_view_that_holds_the_own_share_and_string() {
    view(0);
    view(17);
}

/// The changes lie in the first value of a share and the first byte of a string, or in the last ones.
fn view(end: usize) {
    let mut d = desk(5, 1, "view");
    scored(&mut d, 0, |d, block, call| {
        let mut all = vec![block.call_request(&fix(d, &call)).expect("a request"); 5];
        let (link, string) = (|l: usize| HEAD + LINK * l, |l: usize| HEAD + LINK * 5 + SHORT * l);
        all[0][link(0) + end] ^= 1;
        all[1][string(1) + 47 * end / 17] ^= 1;
        all[2][link(0) + end] ^= 1;
        all[3][link(0)..link(0) + 6].fill(255);
        let c = Some(Abort::Coordinator);
        let whole = all[4].clone();
        assert_eq!(each(d, &all, Signer::call), [c, c, Some(Abort::Nobody), Some(Abort::Malformed), None]);
        // Each refusal has spent its block.
        assert_eq!(each(d, &vec![whole; 5], Signer::call), [c; 5]);
    });
}

#[test]
fn a_tree_opens_only_on_the_listed_secrets() {
    let mut d = desk(3, 1, "secrets");
    scored(&mut d, 0, |d, block, call| {
        let request = block.call_request(&fix(d, &call)).expect("a request");
        let secrets = d.all(|s| s.call(&request)).expect("secrets");
        let mut all = vec![block.open_request(&secrets).expect("a request"); 5];
        // The own secret, the secret and the half of a member that the signer does not verify, and two pairs swapped.
        assert_eq!(verified(1, 5, 3), [0, 4]);
        all[0][HEAD] ^= 1;
        all[1][HEAD + 2 * OPENING + 31] ^= 1;
        all[2][HEAD + 4 * OPENING + 32] ^= 1;
        all[3][HEAD..HEAD + 2 * OPENING].rotate_left(OPENING);
        let n = Some(Abort::Nobody);
        let whole = all[4].clone();
        assert_eq!(each(d, &all, Signer::open), [n, n, n, n, None]);
        assert_eq!(each(d, &vec![whole; 5], Signer::open), [Some(Abort::Coordinator); 5]);
    });
}

#[test]
fn no_response_leaves_on_a_false_proof_or_a_split_view() {
    let (mut d, p) = (desk(5, 4, "answers"), Some(Abort::Proof));
    let mut kept = Vec::new();
    for b in 0..4 {
        scored(&mut d, b, |d, block, call| {
            let mut views = vec![block.call_request(&fix(d, &call)).expect("a request"); 5];
            if b == 0 {
                // Signer 0 sees another string at place 3, so its positions and those that it expects are others.
                views[0][HEAD + LINK * 5 + SHORT * 3] ^= 1;
            }
            let secrets: Vec<_> = (0..5).map(|i| d.signers[i].call(&views[i]).expect("a secret")).collect();
            let request = block.open_request(&secrets).expect("a request");
            let mut proofs = d.all(|s| s.open(&request)).expect("proofs");
            let mut all = block.opened_requests(&proofs).expect("requests");
            let expected = match b {
                0 => [p; 5],
                1 => {
                    // A byte of the path, of the first part, of the test and of the last node, and a lost proof.
                    kept = proofs.clone();
                    let last = all[3].len() - 2;
                    for (i, at) in
                        [HEAD + 2, HEAD + 2 + 48 + 4000, HEAD + 2 + 48 + 7358, last].into_iter().enumerate()
                    {
                        all[i][at] ^= 1;
                    }
                    let cut = all[4].len() - 2 - proofs[0].len();
                    all[4].truncate(cut);
                    [p, p, p, p, Some(Abort::Malformed)]
                }
                2 => {
                    // The proof of the block before, and a reply that is shorter than a path.
                    proofs[1] = kept[1].clone();
                    all = block.opened_requests(&proofs).expect("requests");
                    proofs[0].truncate(47);
                    all[1] = block.opened_requests(&proofs).expect("requests").remove(1);
                    [p; 5]
                }
                _ => [None; 5],
            };
            assert_eq!(each(d, &all, Signer::answer), expected, "{b}");
        });
    }
}

/// Signer 3 lists a string that its first part does not give. All hold one view, and its proof is true.
#[test]
fn a_first_part_must_give_its_listed_string() {
    false_string(0);
    false_string(47);
}

fn false_string(at: usize) {
    let mut d = desk(5, 1, "strings");
    scored(&mut d, 0, |d, block, call| {
        let mut fixed = fix(d, &call);
        fixed[3][LINK + at] ^= 1;
        d.signers[3].move_string(0, at);
        let request = block.call_request(&fixed).expect("a request");
        let request = block.open_request(&d.all(|s| s.call(&request)).expect("secrets")).expect("a request");
        let all = block.opened_requests(&d.all(|s| s.open(&request)).expect("proofs")).expect("requests");
        let p = Some(Abort::Proof);
        assert_eq!(each(d, &all, Signer::answer), [p, p, p, None, p]);
    });
}

/// Fix makes the tests of Prove, and a refusal there spends the block.
#[test]
fn fix_tests_the_call() {
    let mut d = desk(5, 1, "call");
    scored(&mut d, 0, |d, _, call| {
        let (mut sum, mut past) = (call.clone(), call.clone());
        sum[HEAD + 2] ^= 1;
        past[HEAD] = 2;
        assert_eq!(d.signers[0].fix(&past, &[9; 32]), Err(Abort::Coordinator));
        assert!(d.signers[0].fix(&call, &[9; 32]).is_ok());
        assert_eq!(d.signers[1].fix(&sum, &[9; 32]), Err(Abort::Coordinator));
        assert_eq!(d.signers[1].fix(&call, &[9; 32]), Err(Abort::Coordinator));
        let view = d.signers[0].held(0).expect("a pool").0;
        assert!(view.seeds[0] == [0; 32] && view.caps[0].is_empty() && view.mu[0] == [Default::default(); 4]);
    });
}

/// Two blocks share a quartet. Its shares go once both are fixed.
#[test]
fn a_fixed_block_counts_as_closed() {
    let mut d = desk(5, 2, "quartet");
    let mu = |d: &Desk| d.signers[0].held(0).expect("a pool").0.mu[0] == [Default::default(); 4];
    for b in 0..2 {
        scored(&mut d, b, |d, _, call| drop(fix(d, &call)));
        assert_eq!(mu(&d), b == 1);
    }
}

/// Three of five cannot sign, and their shares take a scale. Each step passes, with numbers other than places.
#[test]
fn a_set_need_not_begin_at_zero() {
    let (group, mut keys) = run::small_in(Form::TOSSED, 3, 2, 0);
    let mut group = std::sync::Arc::into_inner(group).expect("one owner");
    group.row.core.signers = 3;
    keys.retain(|k| [1, 3, 4].contains(&k.id));
    let scale = glaze::list::scale(&group.row.core);
    keys.iter_mut().for_each(|k| (k.scale, k.set) = (scale, vec![1, 3, 4]));
    let (ready, pool) = pool::dealt(&group, &keys, 1, &[3; 32], &run::into_window(&group)).expect("a pool");
    let group = std::sync::Arc::new(group);
    let mut d = Desk { signers: run::signers(&group, keys, ready), group, pool };
    scored(&mut d, 0, |d, block, call| {
        let request = block.call_request(&fix(d, &call)).expect("a request");
        let request = block.open_request(&d.all(|s| s.call(&request)).expect("secrets")).expect("a request");
        let all = block.opened_requests(&d.all(|s| s.open(&request)).expect("proofs")).expect("requests");
        assert_eq!(each(d, &all, Signer::answer), [None; 3]);
    });
}

/// The label reads the view, so the masks of a signer with another view stay in the sum.
#[test]
fn responses_under_two_views_do_not_combine() {
    for split in [false, true] {
        let mut d = desk(5, 1, "labels");
        let signed = scored(&mut d, 0, |d, block, call| {
            let request = block.call_request(&fix(d, &call)).expect("a request");
            let request =
                block.open_request(&d.all(|s| s.call(&request)).expect("secrets")).expect("a request");
            let proofs = d.all(|s| s.open(&request)).expect("proofs");
            if split {
                d.signers[2].move_view(0);
            }
            let all = block.opened_requests(&proofs).expect("requests");
            let responses: Vec<_> =
                (0..5).map(|i| d.signers[i].answer(&all[i]).expect("a response")).collect();
            block.combine(block.call().expect("a call"), &responses).is_some()
        });
        assert_eq!(signed, !split);
    }
}

/// Signer 0 of five verifies 4 and 3 alone. It is shown the scores or the shares of 1 and 2 in each other's place, so
/// all sums hold. It then refuses, and so do its two verifiers.
#[test]
fn split_lists_of_scores_and_of_shares_end_the_block() {
    let p = Some(Abort::Proof);
    for (split, expected) in [(0, [None; 5]), (1, [p, p, p, None, None]), (2, [p, p, p, None, None])] {
        let mut d = desk(3, 1, "lists");
        scored(&mut d, 0, |d, block, call| {
            let (mut calls, at) = (vec![call.clone(); 5], call.len() - scores_len());
            if split == 1 {
                let mut scores = wire::get_fps(&call[at..], 5).expect("scores");
                scores.swap(1, 2);
                calls[0] = [&call[..at], &wire::put_fps(&scores)].concat();
            }
            let fixed: Vec<_> =
                (0..5).map(|i| d.signers[i].fix(&calls[i], &[9; 32]).expect("a string")).collect();
            let mut views = vec![block.call_request(&fixed).expect("a request"); 5];
            if split == 2 {
                views[0][HEAD + LINK..HEAD + 3 * LINK].rotate_left(LINK);
            }
            assert!((calls[0] != calls[1], views[0] != views[1]) == (split == 1, split == 2));
            let secrets: Vec<_> = (0..5).map(|i| d.signers[i].call(&views[i]).expect("a secret")).collect();
            let request = block.open_request(&secrets).expect("a request");
            let all = block.opened_requests(&d.all(|s| s.open(&request)).expect("proofs")).expect("requests");
            assert_eq!(each(d, &all, Signer::answer), expected, "{split}");
        });
    }
}

fn scores_len() -> usize {
    wire::put_fps(&[Default::default(); 5]).len()
}

/// The view is formed a second time from the requests. Two runs differ in one bit of the view that signer 0 keeps, so
/// its responses differ by the masks under the two labels.
#[test]
fn the_view_reads_content_attempt_scores_shares_and_strings() {
    let play = |moved: bool| {
        let mut d = desk(5, 1, "formed");
        let toss = d.signers[0].held(0).expect("a pool").0.toss;
        scored(&mut d, 0, |d, block, _| {
            let call = block.prove_request(1);
            let listed = block.call_request(&fix(d, &call)).expect("a request");
            let request =
                block.open_request(&d.all(|s| s.call(&listed)).expect("secrets")).expect("a request");
            let all = block.opened_requests(&d.all(|s| s.open(&request)).expect("proofs")).expect("requests");
            if moved {
                d.signers[0].move_view(0);
            }
            let response = d.signers[0].answer(&all[0]).expect("a response");
            let (set, mu) = ([0, 0, 1, 0, 2, 0, 3, 0, 4, 0], glaze::fips::mu(&d.group.public, M));
            let parts: [&[u8]; 6] =
                [&d.pool.last, &toss, &[0; 4], &set, &mu, &block.reveal_request()[HEAD..]];
            let (content, scores) =
                (wire::digest("glaze-joined/content", &parts), &call[call.len() - scores_len()..]);
            let (links, strings) = listed[HEAD..].split_at(5 * LINK);
            let mut view = wire::digest("glaze-tossed/view", &[&content, &[1, 0], scores, links, strings]);
            view[0] ^= moved as u8;
            let (count, label) = (response.len() * 8 / 20, tossed::label(&view));
            let mut left: Vec<_> = wire::unpack_bits(&response, 20, count)
                .expect("values")
                .into_iter()
                .map(u128::from)
                .collect();
            for pair in &d.signers[0].key().pairs[1..] {
                let mut draw = Draw::new("glaze-joined/mask", &[pair, &label]);
                for x in &mut left {
                    let mut b = [0; 16];
                    draw.fill(&mut b[..10]);
                    *x = (*x + PRIME - u128::from_le_bytes(b) % PRIME) % PRIME;
                }
            }
            left
        })
    };
    assert!(play(false) == play(true));
}

const PRIME: u128 = (1 << 20) - 3;

#[test]
fn a_pool_takes_two_more_rounds_and_ends_on_changed_roots_and_early_secrets() {
    let (group, keys) = quick_in(Form::TOSSED, run::SMALL, 0, 1);
    let (request, mut crs) = (Request::new(&group, &keys[0].set, 2), Crs::new());
    request.expand(&mut crs).expect("a layout");
    let (chain, size) = (group.row.core.chain, request.setting().rooted());
    let play = |round: usize, at: usize| {
        let mut alter = |now: usize, sent: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            assert!(now != chain + 2 || (sent[0].len() >= size && replies[0].len() >= 5 * size));
            if now == round {
                replies[0][at] ^= 1;
            }
        };
        let (seeds, mut meter) = (Seeds::Fixed("glaze-tossed/roots"), Meter::new(5));
        meter.begin(Phase::Offline);
        let end = common::pool::changed::<Plain>(&mut meter, &crs, &keys, &request, seeds, 0, &mut alter);
        (end.is_ok(), meter.of(Phase::Offline).rounds as usize)
    };
    // A change ends the session at the reply to Link at the latest, since the toss reads the chain of digests.
    assert_eq!(play(99, 0), (true, chain + 12));
    for (round, at) in [(2, 0), (2, size), (2, 5 * size - 1), (3, 0), (3, 100), (3, 159)] {
        let (done, rounds) = play(chain + round, at);
        assert!(!done && rounds <= chain + 8, "{round} {at} {rounds}");
    }
}

/// The steps apart from the engine, whose tags and echoes hide these tests in a session.
#[test]
fn roots_and_the_early_toss_run_once_in_order_and_test_their_lists() {
    use glaze_joined::listing::{Lister, Shares};
    let (group, keys) = quick_in(Form::TOSSED, run::SMALL, 0, 1);
    let request = Request::new(&group, &keys[0].set, 2);
    let (s, sid) = (request.setting(), [7; 64]);
    let start = || (0..5).map(|p| Lister::new(s, p, &keys[p].kappa(), &[p as u8; 64])).collect::<Vec<_>>();
    let shares = || Shares { e: vec![Default::default(); 4], mu: vec![Default::default(); 1] };
    assert_eq!(start()[0].list(&sid, shares()).err(), Some(Stop::OutOfTurn));
    assert_eq!(start()[0].early(&vec![0; 5 * s.rooted()], &sid).err(), Some(Stop::OutOfTurn));
    let rooted = || {
        let mut all = start();
        let roots: Vec<u8> = all.iter_mut().flat_map(|l| l.roots(&sid).expect("roots")).collect();
        (all, roots)
    };
    let (mut all, mut roots) = rooted();
    assert_eq!(all[0].roots(&sid).err(), Some(Stop::OutOfTurn));
    assert_eq!(all[1].seed(&[0; 160]).err(), Some(Stop::OutOfTurn));
    assert_eq!(all[2].early(&roots[1..], &sid).err(), Some(Stop::Form));
    roots[3 * s.rooted() + SHORT] ^= 1;
    roots[5 * s.rooted() - 1] ^= 1;
    assert!((3..5).all(|p| all[p].early(&roots, &sid).err() == Some(Stop::OwnEntry)));
    let (mut all, roots) = rooted();
    let secrets: Vec<u8> = all.iter_mut().flat_map(|l| l.early(&roots, &sid).expect("a secret")).collect();
    assert_eq!(all[0].list(&sid, shares()).err(), Some(Stop::OutOfTurn));
    assert_eq!(all[1].seed(&secrets[1..]).err(), Some(Stop::Form));
    assert!(all[2].seed(&secrets).is_ok() && all[2].list(&sid, shares()).is_ok());
    let entry = |digest: u8, flip: usize| {
        let (mut l, mut secrets) = (rooted().0.remove(3), secrets.clone());
        l.early(&roots, &[digest; 64]).expect("a secret");
        secrets.get_mut(flip).into_iter().for_each(|x| *x ^= 1);
        (l.seed(&secrets).err(), l.list(&sid, shares()).ok())
    };
    assert!((0..5).all(|p| entry(7, 32 * p + 31) == (Some(Stop::Opening), None)));
    // The digest after Roots enters the coefficients, and so each node.
    assert!(entry(7, 160).1.is_some() && entry(7, 160).1 != entry(8, 160).1);
}
