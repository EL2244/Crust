//! The checks of a signer that a run with one altered message does not reach alone: each request is made by hand, a
//! false one is refused with the stated reason, and the true one beside it is served.
#[allow(dead_code)]
mod common;
use common::{Dealt, copy_coins};
use glaze::dealer;
use glaze::draw::Draw;
use glaze::link;
use glaze::session::{Abort, Coins, FP_BYTES, Group, Key, Signer, in_window, sum_cells, sum_links};
use glaze_proof::Fp;
use harness::seed::Seeds;
use std::sync::Arc;

const T: usize = 8;
const ALL: [usize; T] = [0, 1, 2, 3, 4, 5, 6, 7];
/// Attempts in a block, fewer than the row's, for speed.
const ATTEMPTS: usize = 3;
const ID: [u8; 32] = [6; 32];
const MESSAGE: &[u8] = b"a message";
const REFUSED: Result<(), Abort> = Err(Abort::Coordinator);

type Replies = Vec<Vec<u8>>;

fn deal() -> (Arc<Group>, Vec<Key>) {
    let seeds = Seeds::Fixed("glaze/blocks");
    let (group, keys) = (0..8)
        .find_map(|s| dealer::deal(T, T, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok())
        .expect("a key");
    let mut group = Arc::into_inner(group).expect("one owner");
    *group.parts().per_block = ATTEMPTS;
    (Arc::new(group), keys)
}

/// The coins of a pool of one block, with each E in the middle of the window.
fn coins(g: &Group) -> Dealt {
    let mut coins = common::deal_coins(&[3; 32], g, ATTEMPTS);
    common::into_window(&mut coins);
    coins
}

fn put(values: &[Fp]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_u64().to_le_bytes()[..FP_BYTES].to_vec()).collect()
}

/// Value i of a list of packed values.
fn value(b: &[u8], i: usize) -> Fp {
    let mut a = [0u8; 8];
    a[..FP_BYTES].copy_from_slice(&b[i * FP_BYTES..(i + 1) * FP_BYTES]);
    Fp::new(u64::from_le_bytes(a))
}

fn flipped(b: &[u8], at: usize) -> Vec<u8> {
    let mut b = b.to_vec();
    b[at] ^= 1;
    b
}

fn verdict<X>(r: Result<X, Abort>) -> Result<(), Abort> {
    r.map(|_| ())
}

/// The request to start a pool of one block for all parties.
fn start(id: [u8; 32]) -> Vec<u8> {
    let numbers = [T].into_iter().chain(0..T).chain([1]);
    id.into_iter().chain(numbers.flat_map(|x| (x as u16).to_le_bytes())).collect()
}

/// The head of a request for the pool's block.
fn head() -> Vec<u8> {
    [&ID[..], &[0, 0]].concat()
}

/// Each signer's reply, with fresh bytes of its own.
fn each(signers: &mut [Signer], f: impl Fn(&mut Signer, &[u8; 32]) -> Result<Vec<u8>, Abort>) -> Replies {
    signers.iter_mut().enumerate().map(|(i, s)| f(s, &[i as u8; 32]).expect("served")).collect()
}

fn refs(replies: &Replies, from: usize) -> Vec<&[u8]> {
    replies.iter().map(|r| &r[from..]).collect()
}

fn settle(g: &Arc<Group>, keys: Vec<Key>, coins: &Dealt, d0: Fp) -> (Vec<Signer>, Vec<u8>) {
    settle_off(g, keys, coins, d0, Fp::ZERO)
}

/// Runs a pool up to the last delivery, which it returns. The last party's shares of E are d0 above the dealt ones and
/// those of the last mask d4 above, and it sends the link shares of the dealt ones, so the MAC check cannot see the change.
fn settle_off(g: &Arc<Group>, keys: Vec<Key>, coins: &Dealt, d0: Fp, d4: Fp) -> (Vec<Signer>, Vec<u8>) {
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    for (i, s) in signers.iter_mut().enumerate() {
        let mut own = copy_coins(&coins.shares[i]);
        own.iter_mut().filter(|_| i == T - 1).for_each(|c| (c.e, c.mu[3]) = (c.e + d0, c.mu[3] + d4));
        s.take_coins(Coins::new(ID, ALL.to_vec(), i, coins.group, coins.chain, coins.far, None, own));
    }
    let first = each(&mut signers, |s, seed| s.pool_start(&start(ID), seed)).concat();
    let secrets = each(&mut signers, |s, _| s.pool_echo(&first)).concat();
    let mut shares = each(&mut signers, |s, _| s.pool_toss(&secrets));
    let coin = &coins.shares[0][0];
    let lambda = std::array::from_fn(|j| (value(&shares[0], j) - coin.mu[j]) * coin.e.inverse());
    shares[T - 1] = put(&link::shares(&coins.shares[T - 1], &lambda).concat());
    let links = sum_links(ATTEMPTS, &refs(&shares, 0)).expect("sums");
    let checks = each(&mut signers, |s, _| s.pool_link(&links)).concat();
    let commits = each(&mut signers, |s, seed| s.pool_check(&checks, seed)).concat();
    let openings = each(&mut signers, |s, _| s.pool_settle(&commits)).concat();
    (signers, openings)
}

/// Signers with a ready pool.
fn ready(d0: Fp) -> (Arc<Group>, Vec<Signer>) {
    let (g, keys) = deal();
    let (mut signers, openings) = settle(&g, keys, &coins(&g), d0);
    signers.iter_mut().for_each(|s| s.pool_ready(&openings).expect("ready"));
    (g, signers)
}

fn reveal_request(g: &Group, commits: &Replies) -> Vec<u8> {
    reveal_on(g, commits, MESSAGE)
}

fn reveal_on(g: &Group, commits: &Replies, message: &[u8]) -> Vec<u8> {
    let cms: Vec<u8> = commits.iter().flat_map(|c| c[..64].to_vec()).collect();
    let sums = sum_cells(g, &refs(commits, 64)).expect("sums");
    [&head()[..], &(message.len() as u32).to_le_bytes(), message, &cms, &sums].concat()
}

/// The sent scores of attempt k.
fn sent(scores: &Replies, k: usize) -> Vec<Fp> {
    scores.iter().map(|s| value(s, k)).collect()
}

fn prove_request(k: usize, sent: &[Fp]) -> Vec<u8> {
    [head(), (k as u16).to_le_bytes().to_vec(), put(sent)].concat()
}

fn answer_request(me: usize, proofs: &Replies) -> Vec<u8> {
    let others = proofs.iter().enumerate().filter(|&(l, _)| l != me);
    head()
        .into_iter()
        .chain(others.flat_map(|(_, p)| [&(p.len() as u32).to_le_bytes()[..], p].concat()))
        .collect()
}

/// The attempts whose scores lie in the window.
fn passed(g: &Group, scores: &Replies) -> Vec<usize> {
    (0..ATTEMPTS).filter(|&k| in_window(g, &sent(scores, k))).collect()
}

/// Commit, Reveal and Score of the block, with each signer's scores.
fn scored(g: &Group, signers: &mut [Signer]) -> Replies {
    scored_on(g, signers, MESSAGE)
}

fn scored_on(g: &Group, signers: &mut [Signer], message: &[u8]) -> Replies {
    let reveal = reveal_on(g, &each(signers, |s, seed| s.commit(&head(), seed)), message);
    let score = [head(), each(signers, |s, _| s.reveal(&reveal, message)).concat()].concat();
    each(signers, |s, seed| s.score(&score, seed))
}

#[test]
fn a_pool_for_another_set_than_the_keys_is_refused() {
    let (g, mut keys) = deal();
    let coins = coins(&g);
    keys[0].set[T - 1] = T;
    for (i, key) in keys.into_iter().enumerate().take(2) {
        let held = coins.coins(ID, &key.set, i);
        let mut s = Signer::new(g.clone(), key);
        s.take_coins(held);
        assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), if i == 0 { REFUSED } else { Ok(()) });
    }
}

#[test]
fn a_pool_names_t_parties_below_n_in_order() {
    let (g, mut keys) = deal();
    let mut s = Signer::new(g.clone(), keys.remove(0));
    s.take_coins(coins(&g).coins(ID, &ALL, 0));
    let (mut fewer, mut above) = (start(ID), start(ID));
    fewer[32] -= 1;
    fewer.drain(34..36);
    above[32 + 2 * T] += 1;
    for (what, request) in [("T - 1", fewer), ("party N", above), ("a repeat", flipped(&start(ID), 34))] {
        assert_eq!(verdict(s.pool_start(&request, &[0; 32])), Err(Abort::Malformed), "{what}");
    }
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), Ok(()));
}

#[test]
fn a_pool_needs_coins_made_for_it_and_a_new_id() {
    let (g, mut keys) = deal();
    let dealt = coins(&g);
    let first = |count: usize| {
        let own = copy_coins(&dealt.shares[0][..count]);
        Coins::new(ID, ALL.to_vec(), 0, dealt.group, dealt.chain, dealt.far, None, own)
    };
    let mut s = Signer::new(g, keys.remove(0));
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), REFUSED, "no coins");
    s.take_coins(first(ATTEMPTS - 1));
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), REFUSED, "too few coins");
    s.take_coins(first(0));
    assert_eq!(verdict(s.pool_start(&flipped(&start(ID), 34 + 2 * T), &[0; 32])), REFUSED, "no block");
    s.take_coins(first(ATTEMPTS));
    assert_eq!(verdict(s.pool_start(&start([7; 32]), &[0; 32])), REFUSED, "coins of another pool");
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), Ok(()));
    s.take_coins(first(ATTEMPTS));
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), REFUSED, "the last pool's id");
    s.take_coins(dealt.coins([7; 32], &ALL, 0));
    assert_eq!(verdict(s.pool_start(&start([7; 32]), &[0; 32])), Ok(()));
}

#[test]
fn the_echo_must_hold_the_own_root_and_commitments() {
    let (g, mut keys) = deal();
    let mut s = Signer::new(g.clone(), keys.remove(0));
    s.take_coins(coins(&g).coins(ID, &ALL, 0));
    let mut echo = s.pool_start(&start(ID), &[0; 32]).expect("started");
    echo.resize(192 * T, 0);
    for (what, at) in [("root", 0), ("toss commitment", 64), ("check commitment", 128)] {
        assert_eq!(verdict(s.pool_echo(&flipped(&echo, at))), REFUSED, "{what}");
    }
    assert_eq!(verdict(s.pool_echo(&echo)), Ok(()));
}

#[test]
fn no_block_is_committed_before_the_check_of_the_macs() {
    let (g, keys) = deal();
    let (mut signers, openings) = settle(&g, keys, &coins(&g), Fp::ZERO);
    assert_eq!(verdict(signers[0].commit(&head(), &[0; 32])), REFUSED);
    assert_eq!(signers[0].pool_ready(&openings), Ok(()));
    assert_eq!(verdict(signers[0].commit(&head(), &[0; 32])), Ok(()));
}

#[test]
fn a_failed_check_of_the_macs_ends_the_pool() {
    let (g, keys) = deal();
    let mut coins = coins(&g);
    coins.shares[5][1].macs[2][1] += Fp::ONE;
    let (mut signers, openings) = settle(&g, keys, &coins, Fp::ZERO);
    // A malformed delivery leaves the pool in place, and the failed check removes it.
    assert_eq!(signers[0].pool_ready(&[]), Err(Abort::Malformed));
    assert_eq!(signers[0].pool_ready(&openings), Err(Abort::Nobody));
    assert_eq!(signers[0].pool_ready(&[]), REFUSED);
}

#[test]
fn the_check_reads_each_mac_under_a_coefficient_of_its_own() {
    let g = deal().0;
    let (seed, lambda) = ([5; 64], [Fp::new(2), Fp::new(3), Fp::new(5), Fp::new(7)]);
    let rho = link::coefficients(&seed, ATTEMPTS);
    let mut d = Draw::new("glaze/check-coefficients", &[&seed]);
    assert!(rho.as_flattened().iter().all(|&x| x == Fp::new(d.below(glaze::params::P))));
    // The sum of all check shares, after a change of some MACs of one party: (attempt, value, amount).
    let holds = |faults: &[(usize, usize, Fp)]| {
        let mut c = coins(&g);
        let sent: Vec<_> = c.shares.iter().map(|own| link::shares(own, &lambda)).collect();
        let sum = |k: usize, j: usize| sent.iter().fold(Fp::ZERO, |sum, own| sum + own[k][j]);
        let links: Vec<[Fp; 4]> = (0..ATTEMPTS).map(|k| std::array::from_fn(|j| sum(k, j))).collect();
        faults.iter().for_each(|&(k, v, x)| c.shares[5][k].macs[v][1] += x);
        let shares = c.shares.iter().map(|own| link::check_share(own, &lambda, &links, &rho));
        shares.fold([Fp::ZERO; 3], link::add) == [Fp::ZERO; 3]
    };
    assert!(holds(&[]));
    for (k, v) in (0..ATTEMPTS).flat_map(|k| (0..5).map(move |v| (k, v))) {
        assert!(!holds(&[(k, v, Fp::ONE)]), "attempt {k}, value {v}");
    }
    assert!(!holds(&[(1, 1, Fp::ONE), (1, 2, -Fp::ONE)]), "two faults in one attempt");
    assert!(!holds(&[(0, 2, Fp::ONE), (2, 2, -Fp::ONE)]), "two faults in two attempts");
}

#[test]
fn each_coordinate_of_the_check_must_sum_to_zero() {
    // The last party commits to its share plus one in a coordinate, and each of three members sees another one.
    let (g, keys) = deal();
    let dealt = coins(&g);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    signers.iter_mut().enumerate().for_each(|(i, s)| s.take_coins(dealt.coins(ID, &ALL, i)));
    let first = each(&mut signers, |s, seed| s.pool_start(&start(ID), seed)).concat();
    let secrets = each(&mut signers, |s, _| s.pool_echo(&first)).concat();
    let links =
        sum_links(ATTEMPTS, &refs(&each(&mut signers, |s, _| s.pool_toss(&secrets)), 0)).expect("sums");
    let checks = each(&mut signers, |s, _| s.pool_link(&links)).concat();
    let commits = each(&mut signers, |s, seed| s.pool_check(&checks, seed));
    let last = signers[T - 1].pool_settle(&commits.concat()).expect("served");
    let mut lists = Vec::new();
    for me in 0..T - 1 {
        let share: Vec<Fp> = (0..3).map(|c| value(&last, c) + Fp::new((c == me) as u64)).collect();
        let (mut shown, opening) = (commits.clone(), [&put(&share), &last[18..]].concat());
        let parts: [&[u8]; 4] = [&ID, &[T as u8 - 1, 0], &opening[..18], &opening[18..]];
        Draw::new("glaze/check-commit", &parts).fill(&mut shown[T - 1]);
        lists.push((signers[me].pool_settle(&shown.concat()).expect("served"), opening));
    }
    let honest: Vec<u8> = lists.iter().flat_map(|(own, _)| own.clone()).collect();
    for (me, (_, opening)) in lists.iter().enumerate() {
        let expected = if me < 3 { Err(Abort::Nobody) } else { Ok(()) };
        assert_eq!(signers[me].pool_ready(&[&honest[..], opening].concat()), expected, "{me}");
    }
}

#[test]
fn no_step_of_the_pool_runs_again_later() {
    let (g, keys) = deal();
    let dealt = coins(&g);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    signers.iter_mut().enumerate().for_each(|(i, s)| s.take_coins(dealt.coins(ID, &ALL, i)));
    let call = |s: &mut Signer, n: usize, request: &[u8]| match n {
        0 => s.pool_echo(request),
        1 => s.pool_toss(request),
        2 => s.pool_link(request),
        3 => s.pool_check(request, &[1; 32]),
        4 => s.pool_settle(request),
        _ => s.pool_ready(request).map(|_| Vec::new()),
    };
    let mut replies = each(&mut signers, |s, seed| s.pool_start(&start(ID), seed));
    let mut requests = Vec::new();
    for n in 0..6 {
        let links = || sum_links(ATTEMPTS, &refs(&replies, 0)).expect("sums");
        requests.push(if n == 2 { links() } else { replies.concat() });
        replies = each(&mut signers, |s, _| call(s, n, &requests[n]));
        for again in 0..=n {
            let r = call(&mut signers[0], again, &requests[again]);
            assert_eq!(verdict(r), REFUSED, "step {again} after step {n}");
        }
    }
}

/// Step n of a block: Commit, Reveal, Score, Prove, Answer.
fn step(s: &mut Signer, n: usize, request: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
    match n {
        0 => s.commit(request, seed),
        1 => s.reveal(request, MESSAGE),
        2 => s.score(request, seed),
        3 => s.prove(request),
        _ => s.answer(request),
    }
}

#[test]
fn each_step_of_a_block_runs_once_and_in_order() {
    let (g, mut signers) = ready(Fp::ZERO);
    // Requests for the steps to come, well-formed up to the check of the state, each replaced at its turn.
    let blank = vec![vec![0; 64 + ATTEMPTS * g.cells_bytes()]; T];
    let mut requests = [
        head(),
        reveal_request(&g, &blank),
        [head(), vec![0; 32 * T]].concat(),
        prove_request(0, &[Fp::ZERO; T]),
        head(),
    ];
    let (mut replies, mut second) = (Vec::new(), Vec::new());
    for n in 0..5 {
        requests[n] = match n {
            0 => head(),
            1 => reveal_request(&g, &replies),
            2 => [head(), replies.concat()].concat(),
            3 => {
                let k = passed(&g, &replies);
                second = prove_request(k[1], &sent(&replies, k[1]));
                prove_request(k[0], &sent(&replies, k[0]))
            }
            _ => answer_request(0, &replies),
        };
        for later in n + 1..5 {
            let r = step(&mut signers[0], later, &requests[later], &[9; 32]);
            assert_eq!(verdict(r), REFUSED, "step {later} before step {n}");
        }
        // Another pool, a block past the end and, at Prove, an attempt past the end.
        for at in [0, 32, 35].into_iter().take(if n == 3 { 3 } else { 2 }) {
            let r = step(&mut signers[0], n, &flipped(&requests[n], at), &[9; 32]);
            assert_eq!(verdict(r), REFUSED, "step {n} with byte {at} changed");
        }
        let who = if n < 4 { T } else { 1 };
        replies = each(&mut signers[..who], |s, seed| step(s, n, &requests[n], seed));
        for again in 0..=n {
            let r = step(&mut signers[0], again, &requests[again], &[9; 32]);
            assert_eq!(verdict(r), REFUSED, "step {again} after step {n}");
        }
    }
    // Another attempt of the block passed too, and its leaf stays closed.
    assert_eq!(verdict(signers[1].prove(&second)), REFUSED);
}

#[test]
fn reveal_needs_the_own_commitment() {
    let (g, mut signers) = ready(Fp::ZERO);
    let reveal = reveal_request(&g, &each(&mut signers, |s, seed| s.commit(&head(), seed)));
    let changed = flipped(&reveal, 34 + 4 + MESSAGE.len() + 64 * 2);
    assert_eq!(verdict(signers[2].reveal(&changed, MESSAGE)), REFUSED);
    assert_eq!(verdict(signers[2].reveal(&reveal, MESSAGE)), Ok(()));
    assert_eq!(verdict(signers[3].reveal(&changed, MESSAGE)), Ok(()), "its own commitment stands");
}

#[test]
fn prove_needs_the_own_score() {
    let (g, mut signers) = ready(Fp::ZERO);
    let scores = scored(&g, &mut signers);
    let k = passed(&g, &scores)[0];
    // The sum stays in the window.
    let mut changed = sent(&scores, k);
    changed[3] += Fp::ONE;
    assert_eq!(verdict(signers[3].prove(&prove_request(k, &changed))), REFUSED);
    assert_eq!(verdict(signers[3].prove(&prove_request(k, &sent(&scores, k)))), REFUSED, "used");
    assert_eq!(verdict(signers[4].prove(&prove_request(k, &changed))), Ok(()), "its own score stands");
}

/// On this message, found by a search, attempt 2 is void. It scores zero, and Prove refuses it on scores that hold the
/// own one and lie in the window.
#[test]
fn a_void_attempt_is_not_proved() {
    let (g, mut signers) = ready(Fp::ZERO);
    let scores = scored_on(&g, &mut signers, &389_832u64.to_le_bytes());
    for k in 0..ATTEMPTS {
        let mut listed = sent(&scores, k);
        assert_eq!(listed.iter().all(|x| *x == Fp::ZERO), k == 2);
        listed[T - 1] = listed[..T - 1].iter().fold(Fp::new(g.derived().level as u64), |left, x| left - *x);
        assert!(in_window(&g, &listed));
        let made = signers[k].prove(&prove_request(k, &listed));
        assert_eq!(verdict(made), if k == 2 { REFUSED } else { Ok(()) });
    }
}

/// A copy made after Score proves an attempt in the same bytes, also after a refusal and on other listed scores.
#[test]
fn a_copy_proves_an_attempt_in_the_same_bytes() {
    let run = |again: bool| {
        let (g, mut signers) = ready(Fp::ZERO);
        let scores = scored(&g, &mut signers);
        let k = passed(&g, &scores)[0];
        let mut listed = sent(&scores, k);
        if again {
            let long = [prove_request(k, &listed), vec![0]].concat();
            assert_eq!(verdict(signers[1].prove(&long)), Err(Abort::Malformed));
            (listed[2], listed[3]) = (listed[3], listed[2]);
        }
        signers[1].prove(&prove_request(k, &listed)).expect("a proof")
    };
    assert!(run(false) == run(true));
}

/// Each signer's reply to Prove on the first attempt that passed.
fn proved(g: &Group, signers: &mut [Signer]) -> Replies {
    let scores = scored(g, signers);
    let k = passed(g, &scores)[0];
    let request = prove_request(k, &sent(&scores, k));
    each(signers, |s, _| s.prove(&request))
}

#[test]
fn a_false_path_or_proof_names_its_party() {
    let (g, mut signers) = ready(Fp::ZERO);
    let proofs = proved(&g, &mut signers);
    // After the view, the links, the leaf and its salt: the leaf's path, the block's commitment, its path and the proof.
    let path = 72 + FP_BYTES * (4 + glaze_proof::relation::LEAF) + g.proof().salt_bytes;
    let block_path = path + 64 * glaze::tree::depth(1 + ATTEMPTS) + 64;
    let proof = proofs[0].len().min(proofs[T - 1].len()) - 100;
    let places = [path, block_path, proof].into_iter().flat_map(|at| [(0, at), (T - 1, at)]);
    for (me, (who, at)) in (1..).zip(places) {
        let mut changed = proofs.clone();
        changed[who][at] ^= 1;
        assert_eq!(
            verdict(signers[me].answer(&answer_request(me, &changed))),
            Err(Abort::Party(who)),
            "{at}"
        );
        assert_eq!(verdict(signers[me].answer(&answer_request(me, &proofs))), REFUSED, "used");
    }
    assert_eq!(verdict(signers[0].answer(&answer_request(0, &proofs))), Ok(()));
    // Of two false replies the first is named.
    let mut two = proofs.clone();
    (two[5][path], two[6][path]) = (two[5][path] ^ 1, two[6][path] ^ 1);
    assert_eq!(verdict(signers[7].answer(&answer_request(7, &two))), Err(Abort::Party(5)));
}

#[test]
fn a_false_share_of_e_in_the_leaf_fails_the_sum_of_the_links() {
    // The last party's leaf, score and proof hold E plus a tenth of a nat, so its proof holds.
    for (d0, expected) in [(59_484_748_980, Err(Abort::Nobody)), (0, Ok(()))] {
        let (g, mut signers) = ready(Fp::new(d0));
        let proofs = proved(&g, &mut signers);
        assert_eq!(verdict(signers[0].answer(&answer_request(0, &proofs))), expected);
    }
}

#[test]
fn a_false_share_of_the_last_mask_fails_the_sum_of_the_links() {
    let (g, keys) = deal();
    let (mut signers, openings) = settle_off(&g, keys, &coins(&g), Fp::ZERO, Fp::ONE);
    signers.iter_mut().for_each(|s| s.pool_ready(&openings).expect("ready"));
    let proofs = proved(&g, &mut signers);
    assert_eq!(verdict(signers[0].answer(&answer_request(0, &proofs))), Err(Abort::Nobody));
}

/// The verdict of Pool1 for party 0 on a changed key and changed coins.
fn started(g: &Arc<Group>, key: impl Fn(&mut Key), made: impl Fn(&mut Dealt)) -> Result<(), Abort> {
    let (mut own, mut dealt) = (deal().1.remove(0), coins(g));
    key(&mut own);
    made(&mut dealt);
    let mut s = Signer::new(g.clone(), own);
    s.take_coins(dealt.coins(ID, &ALL, 0));
    verdict(s.pool_start(&start(ID), &[0; 32]))
}

#[test]
fn a_key_of_another_group_row_or_shape_is_refused() {
    let g = deal().0;
    assert_eq!(started(&g, |_| {}, |_| {}), Ok(()));
    // The coins name the same other key, so the key's own test alone refuses.
    assert_eq!(started(&g, |k| k.group[0] ^= 1, |c| c.group[0] ^= 1), Err(Abort::Key), "public key");
    assert_eq!(started(&g, |k| k.group[0] ^= 1, |_| {}), Err(Abort::Key), "public key, on the group's coins");
    type Change = fn(&mut Key);
    let changes: [(&str, Change); 19] = [
        ("variances", |k| k.tested.variances[1].0 += 1),
        ("multiplier", |k| k.tested.bound.0 += 1),
        ("bound", |k| k.tested.bound.1 += 1),
        ("format", |k| k.tested.l += 1),
        ("rest", |k| k.tested.rest.x.truncate(10)),
        ("share", |k| k.share.truncate(10)),
        ("too few pair keys", |k| k.pairs.truncate(T - 1)),
        ("too many pair keys", |k| k.pairs.push([0; 32])),
        ("two scales", |k| k.tested.rest.scale = 6),
        ("the scale of another class", |k| (k.scale, k.tested.rest.scale) = (60, 60)),
        ("the first pair key zero", |k| k.pairs[1] = [0; 32]),
        ("the last pair key zero", |k| k.pairs[T - 1] = [0; 32]),
        ("the first two pair keys equal", |k| k.pairs[1] = k.pairs[2]),
        ("the first and the last pair key equal", |k| k.pairs[T - 1] = k.pairs[1]),
        ("the own key zero", |k| k.pairs[0] = [0; 32]),
        ("the own key as the first pair key", |k| k.pairs[0] = k.pairs[1]),
        ("the own key as the last pair key", |k| k.pairs[0] = k.pairs[T - 1]),
        ("scale 0", |k| (k.scale, k.tested.rest.scale) = (0, 0)),
        ("scale q", |k| (k.scale, k.tested.rest.scale) = (glaze::params::Q, glaze::params::Q)),
    ];
    for (what, change) in changes {
        assert_eq!(started(&g, change, |_| {}), Err(Abort::Key), "{what}");
    }
    // Keys that differ in one byte, or from zero in one byte, pass.
    let near = |k: &mut Key| {
        (k.pairs[0], k.pairs[2], k.pairs[3]) = (k.pairs[1], k.pairs[1], [0; 32]);
        k.pairs[0][7] ^= 1;
        k.pairs[2][31] ^= 1;
        k.pairs[3][0] = 1;
    };
    assert_eq!(started(&g, near, |_| {}), Ok(()));
    assert_eq!(
        started(&g, |k| (k.id, k.pairs[0]) = (T, [9; 32]), |_| {}),
        Err(Abort::Key),
        "a party with no place among the keys"
    );
    // A key of a second deal, with coins that name it.
    let level = glaze_proof::Params::level192();
    let (other, mut keys) = (0..8).find_map(|s| dealer::deal(T, T, level, &[s; 32]).ok()).expect("a key");
    let mut s = Signer::new(g.clone(), keys.remove(0));
    s.take_coins(coins(&other).coins(ID, &ALL, 0));
    assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), Err(Abort::Key), "another deal");
}

/// At N = T the share is the rest. With one party more, it is short, and zero if the rest is.
#[test]
fn a_share_must_fit_its_rest() {
    let g = deal().0;
    for (j, i) in [(0, 0), (5, 100), (10, 255)] {
        assert_eq!(started(&g, |k| k.share[j][i] ^= 1, |_| {}), Err(Abort::Key), "share");
        assert_eq!(started(&g, |k| k.tested.rest.x[j][i] ^= 1, |_| {}), Err(Abort::Key), "rest");
    }
    let other = deal().1.remove(1);
    assert_eq!(started(&g, |k| k.share.clone_from(&other.share), |_| {}), Err(Abort::Key), "another share");
    let short = |k: &mut Key| (k.share.truncate(10), k.tested.rest.x.truncate(10)).0;
    assert_eq!(started(&g, short, |_| {}), Err(Abort::Key), "both short");
    let mut wide = Arc::into_inner(deal().0).expect("one owner");
    wide.parts().row.n += 1;
    let wide = Arc::new(wide);
    let at = |change: &dyn Fn(&mut Key)| {
        let scaled = |k: &mut Key| {
            (k.scale, k.tested.rest.scale) = (2, 2);
            k.pairs.push([0; 32]);
            change(k);
        };
        started(&wide, scaled, |_| {})
    };
    assert_eq!(at(&|k| k.share[0][0] ^= 1), Ok(()), "no test ties a share to its rest");
    // Repeats that would cancel: the own key at two places outside the set, and one key at three places inside it.
    let mut wider = Arc::into_inner(deal().0).expect("one owner");
    wider.parts().row.n += 2;
    let wider = Arc::new(wider);
    for (place, verdict) in [(1, Ok(())), (0, Err(Abort::Key))] {
        let twice = |k: &mut Key| {
            (k.scale, k.tested.rest.scale) = (6, 6);
            k.pairs.extend([k.pairs[place]; 2]);
        };
        assert_eq!(started(&wider, twice, |_| {}), verdict);
    }
    assert_eq!(started(&g, |k| (k.pairs[2], k.pairs[3]) = (k.pairs[1], k.pairs[1]), |_| {}), Err(Abort::Key));
    assert_eq!(
        started(&g, |k| (k.pairs[2], k.pairs[4], k.pairs[3]) = (k.pairs[1], k.pairs[3], k.pairs[3]), |_| {}),
        Err(Abort::Key)
    );
    for ((j, i), sign) in [(0, 0), (10, 255)].into_iter().flat_map(|p| [(p, 1), (p, -1)]) {
        assert_eq!(at(&|k| k.share[j][i] = sign * ((1 << 40) - 1)), Ok(()));
        assert_eq!(at(&|k| k.share[j][i] = sign << 40), Err(Abort::Key));
        let zero = |k: &mut Key| {
            k.share.iter_mut().chain(&mut k.tested.rest.x).for_each(|p| p.fill(0));
        };
        assert_eq!(at(&zero), Ok(()));
        assert_eq!(at(&|k| (zero(k), k.share[j][i] = sign).0), Err(Abort::Key), "a zero rest");
        assert_eq!(at(&|k| (zero(k), k.tested.rest.x[j][i] = sign).0), Ok(()));
    }
}

#[test]
fn coins_for_another_party_key_chain_or_far_are_refused() {
    let g = deal().0;
    assert_eq!(started(&g, |k| (k.id, k.pairs[0]) = (1, [9; 32]), |_| {}), Err(Abort::Key), "party");
    assert_eq!(started(&g, |_| {}, |c| c.group[63] ^= 1), Err(Abort::Key), "key");
    assert_eq!(started(&g, |_| {}, |c| c.chain += 1), Err(Abort::Key), "chain");
    assert_eq!(started(&g, |_| {}, |c| c.far += 1), Err(Abort::Key), "far");
    assert_eq!(started(&g, |_| {}, |_| {}), Ok(()));
}

#[test]
fn a_late_refusal_of_pool1_uses_up_the_coins() {
    let (g, mut keys) = deal();
    // A coefficient of kappa past its three digits has no place in the block's commitment.
    keys[0].tested.kappa[1] = glaze::key::KAPPA_MAX + 1;
    keys[1].tested.kappa[1] = glaze::key::KAPPA_MAX;
    for (i, key) in keys.into_iter().enumerate().take(2) {
        let mut s = Signer::new(g.clone(), key);
        s.take_coins(coins(&g).coins(ID, &ALL, i));
        let first = verdict(s.pool_start(&start(ID), &[0; 32]));
        assert_eq!(first, if i == 0 { Err(Abort::Nobody) } else { Ok(()) });
        assert_eq!(verdict(s.pool_start(&start(ID), &[0; 32])), REFUSED);
    }
}

#[test]
fn a_change_of_the_own_value_names_nobody() {
    // At each step that opens commitments, a changed value of the first, second or last party names it at
    // party 2 and nobody at its own place.
    let (g, keys) = deal();
    let dealt = coins(&g);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    signers.iter_mut().enumerate().for_each(|(i, s)| s.take_coins(dealt.coins(ID, &ALL, i)));
    type Step<'a> = &'a dyn Fn(&mut Signer, usize) -> Result<(), Abort>;
    let both = |signers: &mut [Signer], f: Step| {
        for p in [0, 1, T - 1] {
            assert_eq!((f(&mut signers[2], p), f(&mut signers[p], p)), (Err(Abort::Party(p)), REFUSED));
        }
    };
    let first = each(&mut signers, |s, seed| s.pool_start(&start(ID), seed)).concat();
    let secrets = each(&mut signers, |s, _| s.pool_echo(&first)).concat();
    both(&mut signers, &|s, p| verdict(s.pool_toss(&flipped(&secrets, 32 * p))));
    // Of two changed values the first is named.
    let two = flipped(&flipped(&secrets, 32), 64);
    assert_eq!(verdict(signers[0].pool_toss(&two)), Err(Abort::Party(1)));
    assert_eq!(verdict(signers[1].pool_toss(&two)), REFUSED);
    let shares = each(&mut signers, |s, _| s.pool_toss(&secrets));
    let links = sum_links(ATTEMPTS, &refs(&shares, 0)).expect("sums");
    // A value of six bytes at or above P is no link.
    let above = [&(glaze::params::P + value(&links, 0).to_u64()).to_le_bytes()[..6], &links[6..]].concat();
    assert_eq!(verdict(signers[0].pool_link(&above)), Err(Abort::Malformed));
    let checks = each(&mut signers, |s, _| s.pool_link(&links)).concat();
    both(&mut signers, &|s, p| verdict(s.pool_check(&flipped(&checks, 32 * p), &[0; 32])));
    let commits = each(&mut signers, |s, seed| s.pool_check(&checks, seed)).concat();
    // The share stays closed unless the own commitment stands in the list.
    assert_eq!(verdict(signers[1].pool_settle(&flipped(&commits, 64))), REFUSED);
    let openings = each(&mut signers, |s, _| s.pool_settle(&commits)).concat();
    both(&mut signers, &|s, p| s.pool_ready(&flipped(&openings, 50 * p + 18)));
    signers.iter_mut().for_each(|s| s.pool_ready(&openings).expect("ready"));
    let reveal = reveal_request(&g, &each(&mut signers, |s, seed| s.commit(&head(), seed)));
    let score = [head(), each(&mut signers, |s, _| s.reveal(&reveal, MESSAGE)).concat()].concat();
    both(&mut signers, &|s, p| verdict(s.score(&flipped(&score, 34 + 32 * p), &[0; 32])));
    each(&mut signers, |s, seed| s.score(&score, seed));
}

#[test]
fn the_check_share_is_the_specifications() {
    // Party 0's opened share, formed again from the labels and inputs of section 7: toss seed, check seed, view and pads.
    let (g, keys) = deal();
    let (dealt, pairs) = (coins(&g), keys[0].pairs.clone());
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    signers.iter_mut().enumerate().for_each(|(i, s)| s.take_coins(dealt.coins(ID, &ALL, i)));
    let first = each(&mut signers, |s, seed| s.pool_start(&start(ID), seed));
    let secrets = each(&mut signers, |s, _| s.pool_echo(&first.concat()));
    let shares = each(&mut signers, |s, _| s.pool_toss(&secrets.concat()));
    let links = sum_links(ATTEMPTS, &refs(&shares, 0)).expect("sums");
    let checks = each(&mut signers, |s, _| s.pool_link(&links));
    let commits = each(&mut signers, |s, seed| s.pool_check(&checks.concat(), seed));
    let opened = signers[0].pool_settle(&commits.concat()).expect("served");
    let hash = |label: &str, parts: Vec<&[u8]>| {
        let mut out = [0; 64];
        Draw::new(label, &parts).fill(&mut out);
        out
    };
    let names: Vec<[u8; 2]> = (0..T as u16).map(u16::to_le_bytes).collect();
    let each_member = (0..T).flat_map(|i| [&names[i][..], &first[i][..64], &first[i][64..128], &secrets[i]]);
    let toss = hash("glaze/toss", [&g.public().tr[..], &ID].into_iter().chain(each_member).collect());
    let each_member = (0..T).flat_map(|i| [&names[i][..], &first[i][128..], &checks[i]]);
    let check = hash("glaze/check", [&ID[..], &toss].into_iter().chain(each_member).collect());
    let view = hash("glaze/check-view", vec![&toss, &check, &links]);
    let mut d = Draw::new("glaze/link", &[&toss]);
    let lambda: [Fp; 4] = std::array::from_fn(|_| Fp::new(d.below(glaze::params::P)));
    let values: Vec<[Fp; 4]> =
        (0..ATTEMPTS).map(|k| std::array::from_fn(|j| value(&links, 4 * k + j))).collect();
    let mut share =
        link::check_share(&dealt.shares[0], &lambda, &values, &link::coefficients(&check, ATTEMPTS));
    for other in 1..T {
        let mut d = Draw::new("glaze/check-pad", &[&pairs[other], &ID, &view, &names[0], &names[other]]);
        share = link::add(share, std::array::from_fn(|_| Fp::new(d.below(glaze::params::P))));
    }
    assert_eq!(opened[..18], put(&share));
}

#[test]
fn a_score_that_stops_leaves_the_block_unscored() {
    // Party 0's kappa rises until kappa c passes b for one challenge in about four, which the key check bars.
    let (mut stopped, mut served) = (0, 0);
    for lift in 0..6 {
        let (g, mut keys) = deal();
        let kappa = &mut keys[0].tested.kappa;
        let others: i64 = kappa[1..].iter().map(|k| k * k).sum();
        kappa[0] = (g.derived().b * g.derived().b / 49 - others).isqrt() - 60 + lift;
        let (mut signers, openings) = settle(&g, keys, &coins(&g), Fp::ZERO);
        signers.iter_mut().for_each(|s| s.pool_ready(&openings).expect("ready"));
        let reveal = reveal_request(&g, &each(&mut signers, |s, seed| s.commit(&head(), seed)));
        let score = [head(), each(&mut signers, |s, _| s.reveal(&reveal, MESSAGE)).concat()].concat();
        if signers[0].score(&score, &[0; 32]).is_ok() {
            served += 1;
            continue;
        }
        stopped += 1;
        assert_eq!(verdict(signers[0].score(&score, &[0; 32])), Err(Abort::Nobody));
        assert_eq!(verdict(signers[0].prove(&prove_request(2, &[Fp::ZERO; T]))), REFUSED);
    }
    assert!(stopped > 0 && served > 0, "{stopped} stopped, {served} served");
}

#[test]
fn a_retired_block_serves_no_step() {
    let (g, keys) = deal();
    let (mut signers, openings) = settle(&g, keys, &coins(&g), Fp::ZERO);
    assert_eq!(signers[0].retire(0), REFUSED, "before the check of the MACs");
    signers.iter_mut().for_each(|s| s.pool_ready(&openings).expect("ready"));
    assert_eq!(signers[0].retire(1), REFUSED, "past the end");
    let scores = scored(&g, &mut signers);
    let k = passed(&g, &scores)[0];
    let request = prove_request(k, &sent(&scores, k));
    assert_eq!(signers[0].retire(0), Ok(()));
    assert_eq!(verdict(signers[0].prove(&request)), REFUSED);
    assert_eq!(verdict(signers[1].prove(&request)), Ok(()));
}

#[test]
fn the_window_is_closed_below_and_open_above() {
    let g = deal().0;
    let (level, window) = (g.derived().level, g.derived().window);
    for (sum, inside) in
        [(level - 1, false), (level, true), (level + window - 1, true), (level + window, false)]
    {
        // The scores add modulo P.
        assert_eq!(in_window(&g, &[Fp::from_i64(sum + 5), Fp::from_i64(-5)]), inside, "{sum}");
    }
}

#[test]
fn a_reply_on_another_view_names_nobody() {
    let (g, mut signers) = ready(Fp::ZERO);
    let proofs = proved(&g, &mut signers);
    // The content, the attempt and the score, and a reply too short to hold a view.
    for (me, at) in [(0, Some(0)), (1, Some(64)), (2, Some(66)), (3, None)] {
        let mut changed = proofs.clone();
        match at {
            Some(at) => changed[5][at] ^= 1,
            None => changed[5].truncate(71),
        }
        assert_eq!(verdict(signers[me].answer(&answer_request(me, &changed))), Err(Abort::Nobody), "{at:?}");
    }
    // A reply on the right view that does not decode names its party, and bytes after the last reply are malformed.
    let mut longer = proofs.clone();
    longer[5].push(0);
    assert_eq!(verdict(signers[4].answer(&answer_request(4, &longer))), Err(Abort::Party(5)));
    let request = [answer_request(6, &proofs), vec![0]].concat();
    assert_eq!(verdict(signers[6].answer(&request)), Err(Abort::Malformed));
    assert_eq!(verdict(signers[7].answer(&answer_request(7, &proofs))), Ok(()));
}

#[test]
fn a_party_below_n_outside_the_set_is_refused() {
    let row = glaze::params::row(5, 7).expect("a row");
    let (g, mut keys) = (40..48).find_map(|s| common::big_key(row, s, 2).ok()).expect("a key");
    let dealt = common::deal_coins(&[3; 32], &g, g.per_block());
    keys[0].id = 5;
    let own = copy_coins(&dealt.shares[0]);
    let mut s = Signer::new(g.clone(), keys.remove(0));
    s.take_coins(Coins::new(ID, vec![0, 1, 2, 3, 4], 5, dealt.group, dealt.chain, dealt.far, None, own));
    let numbers = [5].into_iter().chain(0..5).chain([1]).flat_map(u16::to_le_bytes);
    let request: Vec<u8> = ID.into_iter().chain(numbers).collect();
    assert_eq!(verdict(s.pool_start(&request, &[0; 32])), REFUSED, "outside the set");
}
