//! Plays by copies. A copy is a new process on the old bytes and the recorded requests. Signer 0 is copied, signer 1
//! is good and the others are corrupt. Seven plays show a secret in the plain form, and nothing in the bound form
//! unless the good signer's pair key is read. Two more run in the bound form alone.
#[allow(dead_code)]
mod common;
use common::bound::{self, BUILD};
use common::run;
use glaze::draw::Draw;
use glaze_joined::bound::coordinator::{Block, sums};
use glaze_joined::bound::pool::{CUT, Party, Step};
use glaze_joined::bound::{GATE, Gate, branch, first, gate, link, next, part, revealed, seal};
use glaze_joined::coordinator;
use glaze_joined::form::{BOUND, Form};
use glaze_joined::keys::{Group, Key};
use glaze_joined::listing::FOUR;
use glaze_joined::pool::{Pool, Request};
use glaze_joined::sign::Abort;
use glaze_joined::wire::{self, Digest, HEAD, LINK, prime};
use glaze_proof::Fp;
use glaze_proof::pack::Reader;
use harness::meter::Meter;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::error::Abort as Ended;

const FORM: Form = Form { kind: BOUND, level: 192 };
const M: &[u8] = b"a message";

/// The sum of the gates toward signer 0 on a node, from these parties.
fn toward(key: &Key, node: &Digest, from: &[usize]) -> Gate {
    let mut sum = [0; GATE];
    for &j in from {
        let one = gate(&link(&key.pairs[j], &key.group, j, 0), node, j, 0);
        sum.iter_mut().zip(one).for_each(|(x, y)| *x ^= y);
    }
    sum
}

fn xor(a: &Gate, b: &[u8]) -> Gate {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// The keys that the adversary can try on a node that the good signer has not taken: the corrupt gates alone, and
/// these beside the gate that the good signer sent on the true node. The last key takes a read of its pair key.
fn tries(key: &Key, node: &Digest, good: &[u8]) -> ([Gate; 2], Gate) {
    let (corrupt, others) = (Vec::from_iter(2..key.set.len()), Vec::from_iter(1..key.set.len()));
    let known = toward(key, node, &corrupt);
    ([known, xor(&known, &good[..GATE])], toward(key, node, &others))
}

/// The reply of signer 0 with its four gates and its seal taken off under this key.
fn unsealed(d: &bound::Desk, reply: &[u8], node: &Digest, key: &Gate) -> Vec<u8> {
    let mut out = reply[4 * GATE..].to_vec();
    seal(&d.group.digest, &d.pool.plain.set, node, 0, key, &mut out);
    out
}

fn gated(plain: &[u8], gates: &Gate) -> Vec<u8> {
    [&plain[..HEAD], gates, &plain[HEAD..]].concat()
}

fn ungated(request: &[u8]) -> Vec<u8> {
    [&request[..HEAD], &request[HEAD + GATE..]].concat()
}

/// Whether two lists of scores differ, each by under half a nat: the mask has cancelled.
fn scores_show(one: &[u8], other: &[u8]) -> bool {
    let (Some(a), Some(b)) = (wire::get_fps(one, 2), wire::get_fps(other, 2)) else { return false };
    let half = Fp::new(glaze::params::UNITS_PER_LN2 * 3 / 4);
    a != b && (0..2).all(|k| (a[k] - b[k] + half).to_u64() < 2 * half.to_u64())
}

/// Whether the leaves in two replies to Prove differ by a short vector: the difference of two directions.
fn directions_show(one: &[u8], other: &[u8]) -> bool {
    let leaf = |reply: &[u8]| {
        let mut r = Reader::new(&reply[LINK + 48..]);
        r.bytes(48);
        let mut words = Vec::from_iter((0..952 + 257).map(|_| Fp::new(r.bits(44))));
        words.split_off(952)
    };
    let (a, b, most) = (leaf(one), leaf(other), Fp::new(2 * 4101));
    a != b && (0..257).all(|t| (a[t] - b[t] + most).to_u64() <= 2 * most.to_u64())
}

/// A request for Score with admissible challenges of the coordinator's choice.
fn chosen(group: &Group, head: &[u8]) -> Vec<u8> {
    let fits = |x: &[u8; 64]| glaze::steer::admissible(group.row.core.format, &wire::challenge(group, x));
    let two: Vec<[u8; 64]> = (1..=255u8).map(|i| [i; 64]).filter(fits).take(2).collect();
    [&head[..HEAD], &two.concat()].concat()
}

/// The nodes of Reveal and of Score.
fn nodes(d: &bound::Desk, reveal: &[u8], message: &[u8], score: &[u8]) -> [Digest; 2] {
    let digests = wire::arrays::<64>(&reveal[HEAD..]);
    let (mu, bound) = (glaze::fips::mu(&d.group.public, message), wire::bound(&digests[..5], &digests[5]));
    let node = revealed(&d.pool.trunk, 0, &mu, &bound);
    [node, branch(&node, 3, score)]
}

#[test]
fn a_second_list_of_challenges() {
    let (mut d, mut copy) = (run::Desk::new(5, 2, 1, "lists"), run::Desk::new(5, 2, 1, "lists"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    let scores = d.score(&mut block, &request);
    assert_eq!(copy.commit(0), committed);
    run::reveal(&mut copy.signers[0], &block.reveal_request(), M).expect("a seed");
    let again = copy.signers[0].score(&chosen(&group, &request), &[8; 32]).expect("scores");
    assert!(scores_show(&scores[0], &again), "the plain form");

    let (mut d, mut copy) = (bound::Desk::new(FORM, 1, "lists"), bound::Desk::new(FORM, 1, "lists"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let (seeds, each) = d.reveal(&mut block, M);
    let scores = d.score(&mut block, &each);
    assert_eq!(copy.commit(0, 7), committed);
    let (reveal, other) = (block.reveal_request(), chosen(&group, &each[0]));
    assert_eq!(bound::reveal(&mut copy.signers[0], &reveal, M).expect("a seed"), seeds[0]);
    let again = copy.signers[0].score(&gated(&other, &sums(5, &seeds).expect("gates")[0])).expect("scores");
    let (true_node, node) = (nodes(&d, &reveal, M, &ungated(&each[0]))[1], nodes(&d, &reveal, M, &other)[1]);
    let shown = unsealed(&d, &scores[0], &true_node, &sums(5, &scores).expect("gates")[0]);
    let (keys, read) = tries(d.signers[0].key(), &node, &scores[1]);
    for key in keys.iter().chain([&sums(5, &scores).expect("gates")[0]]) {
        assert!(!scores_show(&shown, &unsealed(&d, &again, &node, key)));
    }
    assert!(scores_show(&shown, &unsealed(&d, &again, &node, &read)), "after a read of the good signer");
}

#[test]
fn a_content_that_the_good_signer_did_not_bind() {
    let (mut d, mut copy) = (run::Desk::new(5, 2, 1, "contents"), run::Desk::new(5, 2, 1, "contents"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    let scores = d.score(&mut block, &request);
    copy.commit(0);
    run::reveal(&mut copy.signers[0], &block.reveal_request(), b"another").expect("a seed");
    let again = copy.signers[0].score(&chosen(&group, &request), &[8; 32]).expect("scores");
    assert!(scores_show(&scores[0], &again), "the plain form");

    let (mut d, mut copy) = (bound::Desk::new(FORM, 1, "contents"), bound::Desk::new(FORM, 1, "contents"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let (seeds, each) = d.reveal(&mut block, M);
    copy.commit(0, 7);
    let (reveal, other) = (block.reveal_request(), chosen(&group, &each[0]));
    let sealed = bound::reveal(&mut copy.signers[0], &reveal, b"another").expect("a reply");
    let node = nodes(&d, &reveal, b"another", &other)[0];
    let (keys, read) = tries(d.signers[0].key(), &node, &seeds[1]);
    let context = glaze_joined::toss::context(&pool.plain.sid, 0, 0);
    let opens =
        |key: &Gate| wire::pad_commit(&context, &unsealed(&d, &sealed, &node, key))[..] == committed[0][..64];
    for key in keys.iter().chain([&sums(5, &seeds).expect("gates")[0]]) {
        assert!(!opens(key));
        assert_eq!(copy.signers[0].score(&gated(&other, key)), Err(Abort::Gates));
    }
    assert!(opens(&read) && copy.signers[0].score(&gated(&other, &read)).is_ok());
}

#[test]
fn proofs_of_two_attempts() {
    let (mut d, mut copy) = (run::Desk::new(5, 2, 1, "proofs"), run::Desk::new(5, 2, 1, "proofs"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    d.score(&mut block, &request);
    let proofs = d.prove(&block.prove_request(0)).expect("proofs");
    copy.commit(0);
    run::reveal(&mut copy.signers[0], &block.reveal_request(), M).expect("a seed");
    copy.signers[0].score(&request, &[8; 32]).expect("scores");
    let again = copy.signers[0].prove(&block.prove_request(1), &[9; 32]).expect("a proof");
    assert!(directions_show(&proofs[0], &again), "the plain form");

    let (mut d, mut copy) = (bound::Desk::new(FORM, 1, "proofs"), bound::Desk::new(FORM, 1, "proofs"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let (_, each) = d.reveal(&mut block, M);
    d.score(&mut block, &each);
    let (other, call) = (block.prove_requests(1), block.prove_requests(0));
    let proofs = d.prove(&call);
    copy.commit(0, 7);
    bound::reveal(&mut copy.signers[0], &block.reveal_request(), M).expect("a seed");
    copy.signers[0].score(&each[0]).expect("scores");
    let again = copy.signers[0].prove(&other[0]).expect("a sealed proof");
    let scored = nodes(&d, &block.reveal_request(), M, &ungated(&each[0]))[1];
    let (true_node, node) = (branch(&scored, 4, &ungated(&call[0])), branch(&scored, 4, &ungated(&other[0])));
    let true_key = sums(5, &proofs).expect("gates")[0];
    let shown = unsealed(&d, &proofs[0], &true_node, &true_key);
    let (keys, read) = tries(d.signers[0].key(), &node, &proofs[1]);
    let answer = block.answer_requests(&proofs).expect("requests");
    for key in keys.iter().chain([&true_key]) {
        assert!(!directions_show(&shown, &unsealed(&d, &again, &node, key)));
        assert_eq!(copy.signers[0].answer(&gated(&ungated(&answer[0]), key)), Err(Abort::Gates));
    }
    assert!(directions_show(&shown, &unsealed(&d, &again, &node, &read)), "after a read of the good signer");
}

#[test]
fn two_states_of_one_block() {
    let (mut d, mut copy) = (run::Desk::new(5, 2, 1, "states"), run::Desk::new(5, 2, 1, "states"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
    let request = d.reveal(&mut block, M);
    let scores = d.score(&mut block, &request);
    copy.signers[0].commit(&request[..HEAD], &[6; 32]).expect("another state");
    run::reveal(&mut copy.signers[0], &block.reveal_request(), M).expect("a seed");
    assert!(scores_show(&scores[0], &copy.signers[0].score(&request, &[8; 32]).expect("scores")));

    let (mut d, mut copy) = (bound::Desk::new(FORM, 1, "states"), bound::Desk::new(FORM, 1, "states"));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
    let block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let other = copy.commit(0, 6);
    assert!(other[0][..64] != committed[0][..64]);
    assert_eq!(bound::reveal(&mut copy.signers[0], &block.reveal_request(), M), Err(Abort::Coordinator));
    let listed = Block::new(&group, &pool, 0, &[&other[..1], &committed[1..]].concat()).expect("sums");
    assert!(bound::reveal(&mut copy.signers[0], &listed.reveal_request(), M).is_ok());
}

#[test]
fn a_replay_returns_the_same_bytes() {
    let play = |d: &mut bound::Desk| {
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let (seeds, each) = d.reveal(&mut block, M);
        let scores = d.score(&mut block, &each);
        let proofs = d.prove(&block.prove_requests(0));
        let each = block.answer_requests(&proofs).expect("requests");
        [committed, seeds, scores, proofs, d.all(|i, s| s.answer(&each[i])).expect("responses")]
    };
    assert!(play(&mut bound::Desk::new(FORM, 1, "replay")) == play(&mut bound::Desk::new(FORM, 1, "replay")));
    // In the plain form new bytes at Prove give a second proof.
    let play = |bytes: u8| {
        let mut d = run::Desk::new(5, 2, 1, "replay");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
        let mut block = coordinator::Block::new(&group, &pool, 0, &committed).expect("sums");
        let request = d.reveal(&mut block, M);
        d.score(&mut block, &request);
        d.signers[0].prove(&block.prove_request(0), &[bytes; 32]).expect("a proof")
    };
    assert!(play(1) != play(2));
}

/// The sum of the responses to one message on attempt 0, its challenge, and the key.
fn released(label: &str, bytes: u8, message: &[u8]) -> (Vec<i64>, [i64; 256], Vec<[i64; 256]>) {
    let mut d = bound::Desk::new(FORM, 1, label);
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, bytes));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let (_, each) = d.reveal(&mut block, message);
    d.score(&mut block, &each);
    let proofs = d.prove(&block.prove_requests(0));
    let each = block.answer_requests(&proofs).expect("requests");
    let responses = d.all(|i, s| s.answer(&each[i])).expect("responses");
    let values = |r: &Vec<u8>| wire::unpack_bits(r, 20, 7 * 256).expect("values");
    let sum = responses
        .iter()
        .map(values)
        .fold(vec![0i64; 7 * 256], |s, v| s.iter().zip(v).map(|(x, y)| x + y as i64).collect());
    let key = (0..7).map(|j| core::array::from_fn(|i| d.signers.iter().map(|s| s.key().share[j][i]).sum()));
    (sum, block.steer(0).expect("a pick").c, key.collect())
}

#[test]
fn with_no_good_signer_two_releases_on_old_bytes_give_the_key() {
    let (z, c, key) = released("all", 7, M);
    for bytes in [7, 6] {
        let (other, d, _) = released("all", bytes, b"another");
        let fits = (0..7).all(|j| {
            let (a, b) = (glaze::ring::mul_sparse(&c, &key[j]), glaze::ring::mul_sparse(&d, &key[j]));
            (0..256).all(|i| prime::reduce_signed(z[256 * j + i] - other[256 * j + i] - a[i] + b[i]) == 0)
        });
        assert_eq!(fits, bytes == 7, "z - z' = (c - c') s");
    }
}

const SEEDS: Seeds = Seeds::Fixed("glaze-joined/copies");
/// With a chain of 4 and 128 points the reply that brings the list has this number in the plain form.
const LIST: usize = 9;

/// Three signers under a threshold of two, and their request.
fn three(form: Form) -> (Vec<Key>, Request, Crs) {
    let (group, keys) = common::pool::cut_in(form, &[0, 1, 2], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1, 2], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    (keys, request, crs)
}

/// The list and the secrets, with another secret of the toss at place 2.
fn tossed_again(sid: &Digest, list: &[u8], secrets: &[u8]) -> [Vec<u8>; 2] {
    let (mut list, mut secrets, size, at) =
        (list.to_vec(), secrets.to_vec(), list.len(), secrets.len() / 3 * 2);
    secrets[at] ^= 1;
    let parts: [&[u8]; 3] = [sid, &[2, 0], &secrets[at..]];
    Draw::new("glaze-joined/toss-commit", &parts).fill(&mut list[size - 64..]);
    [list, secrets]
}

/// A request of a pool in the bound form.
fn request(common: &[u8], parts: &[u8], private: &[u8]) -> Vec<u8> {
    [&(common.len() as u32).to_le_bytes(), parts, common, private].concat()
}

/// The common part, the digests and the private part of such a request.
fn split(request: &[u8]) -> [&[u8]; 3] {
    let (cut, front) = (u32::from_le_bytes(request[..CUT].try_into().expect("four")) as usize, CUT + 3 * 64);
    [&request[front..front + cut], &request[CUT..front], &request[front + cut..]]
}

/// A true run of a pool in the bound form: the requests to signer 0 with their nodes, and the name of the pool.
struct Record {
    keys: Vec<Key>,
    request: Request,
    crs: Crs,
    asked: Vec<Vec<u8>>,
    nodes: Vec<Digest>,
    sid: Digest,
}

impl Record {
    fn new() -> Record {
        let ((keys, request, crs), mut asked) = (three(FORM), Vec::new());
        let mut keep = |_, requests: &mut [Vec<u8>]| asked.push(requests[0].clone());
        let ran = bound::changed::<Plain>(&mut Meter::new(3), &crs, &keys, &request, SEEDS, 0, &mut keep);
        let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
        let mut nodes = vec![first(&keys[0].group, &task, &asked[0])];
        for r in 1..asked.len() {
            let [common, parts, _] = split(&asked[r]);
            nodes.push(next(&nodes[r - 1], r as u32, common, parts));
        }
        let pool = ran.expect("a pool").1;
        assert_eq!(nodes.last(), Some(&pool.trunk));
        Record { keys, request, crs, asked, nodes, sid: pool.plain.sid }
    }

    /// A copy of signer 0 that has taken the requests before this one, on the gates that the true run showed, and
    /// its last message.
    fn copy(&self, before: usize) -> (Party<Plain>, Vec<u8>) {
        let (key, task) = (&self.keys[0], Pool::<Plain>::coordinator(&self.request).expect("a task").1);
        let bytes = SEEDS.get::<64>("pool", 0, 0);
        let (mut party, mut last) =
            Party::open(key, &self.request, &task, &BUILD, 0, &bytes).expect("a start");
        for r in 0..before {
            party.take(&self.asked[r]).expect("gates");
            last = self.pass(&mut party, r, &toward(key, &self.nodes[r], &[1, 2])).expect("a step");
        }
        (party, last)
    }

    fn pass(&self, party: &mut Party<Plain>, round: usize, gates: &Gate) -> Result<Vec<u8>, Ended> {
        if round == 0 {
            return party.start(&self.crs, &self.keys[0], gates);
        }
        match party.pass(&self.crs, gates)? {
            Step::Send(message) => Ok(message),
            Step::Done(_) => Ok(Vec::new()),
        }
    }

    /// The copy takes this request in place of number r. It refuses each sum of gates that the adversary can form,
    /// and goes on after a read of the good signer. It gives the node and the message.
    fn fork(&self, party: &mut Party<Plain>, r: usize, before: &Digest, asked: &[u8]) -> (Digest, Vec<u8>) {
        let ([common, parts, _], key) = (split(asked), &self.keys[0]);
        let node = next(before, r as u32, common, parts);
        party.take(asked).expect("gates");
        let (keys, read) = tries(key, &node, &toward(key, &self.nodes[r], &[1]));
        for gates in keys.iter().chain([&toward(key, &self.nodes[r], &[1, 2])]) {
            assert_eq!(self.pass(party, r, gates), Err(Ended::Echo));
        }
        (node, self.pass(party, r, &read).expect("a step after the read"))
    }
}

#[test]
fn a_second_toss() {
    // The plain form: the copy sends a second share of the link, a second tie and a second proof on its key block.
    let ((keys, plain, crs), mut asked, mut sent) = (three(Form::PLAIN), Vec::new(), Vec::new());
    let mut keep = |_, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        asked.push(replies[0].clone());
        sent.push(messages[0].clone());
    };
    let ran = common::pool::changed::<Plain>(&mut Meter::new(3), &crs, &keys, &plain, SEEDS, 0, &mut keep);
    let (sid, task) = (ran.expect("a pool").1.sid, Pool::<Plain>::coordinator(&plain).expect("a task").1);
    let start = Pool::<Plain>::party(&crs, &keys[0], &plain, &task, 0, &SEEDS.get::<64>("pool", 0, 0));
    let (mut copy, mut last) = start.expect("a start");
    for reply in asked[..LIST].iter().chain(&tossed_again(&sid, &asked[LIST], &asked[LIST + 1])) {
        let Ok(moulin_mpc::session::Step::Send(message)) = copy.round(&crs, reply) else { panic!("a step") };
        last = message;
    }
    let second = |one: &[u8], other: &[u8]| {
        one.len() == other.len()
            && one[..FOUR] != other[..FOUR]
            && one[FOUR..2 * FOUR] != other[FOUR..2 * FOUR]
    };
    assert!(second(&sent[LIST + 2], &last));

    let r = Record::new();
    let [list, secrets] = tossed_again(&r.sid, split(&r.asked[LIST + 1])[0], split(&r.asked[LIST + 2])[0]);
    let (mut copy, parts) = (r.copy(LIST + 1).0, split(&r.asked[LIST + 1])[1]);
    let (node, secret) = r.fork(&mut copy, LIST + 1, &r.nodes[LIST], &request(&list, parts, &[]));
    assert_eq!(secret, secrets[..64]);
    let (_, last) = r.fork(&mut copy, LIST + 2, &node, &request(&secrets, parts, &[]));
    assert!(second(&r.copy(LIST + 3).1, &last), "after a read of the good signer");
    // New secrets under the true list change the node as well.
    let mut copy = r.copy(LIST + 2).0;
    copy.take(&request(&secrets, parts, &[])).expect("gates");
    assert_eq!(r.pass(&mut copy, 1, &toward(&r.keys[0], &r.nodes[LIST + 2], &[1, 2])), Err(Ended::Echo));
}

#[test]
fn another_hidden_slot() {
    let r = Record::new();
    let [common, parts, private] = split(&r.asked[4]);
    // The plain form steps on a changed private part, and sends other shares under the same masks.
    let (keys, plain, crs) = three(Form::PLAIN);
    let run = |flip: u8| {
        let mut sent = Vec::new();
        let mut change = |round: usize, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            sent.push(messages[0].clone());
            if round == 3 {
                let from = replies[0].len() - private.len();
                replies[0][from..].iter_mut().step_by(11).for_each(|x| *x ^= flip);
            }
        };
        let _ =
            common::pool::changed::<Plain>(&mut Meter::new(3), &crs, &keys, &plain, SEEDS, 0, &mut change);
        sent
    };
    let (one, other) = (run(0), run(1));
    assert!(other.len() > 5 && one[..4] == other[..4] && one[4..6] != other[4..6]);
    let (mut changed, mut listed) = (private.to_vec(), parts.to_vec());
    changed[0] ^= 1;
    let mut copy = r.copy(4).0;
    assert_eq!(copy.take(&request(common, parts, &changed)), Err(Ended::OwnEntry));
    listed[..64].copy_from_slice(&part(0, &changed));
    r.fork(&mut copy, 4, &r.nodes[3], &request(common, &listed, &changed));
}

#[test]
fn an_old_draw_in_a_new_session() {
    let r = Record::new();
    let (mut copy, string) = r.copy(0);
    let mut strings = r.asked[0].clone();
    assert_eq!(string, strings[..64]);
    strings[64] ^= 1;
    copy.take(&strings).expect("gates");
    let (key, task) = (&r.keys[0], Pool::<Plain>::coordinator(&r.request).expect("a task").1);
    assert_eq!(r.pass(&mut copy, 0, &toward(key, &r.nodes[0], &[1, 2])), Err(Ended::Echo));
    let nonce = r.pass(&mut copy, 0, &toward(key, &first(&key.group, &task, &strings), &[1, 2]));
    assert!(nonce.expect("a start") != r.copy(1).1, "the coins follow all strings");
    // Another build, count or draw gives another string.
    let bytes = SEEDS.get::<64>("pool", 0, 0);
    let open = |build, count, bytes| Party::<Plain>::open(key, &r.request, &task, build, count, bytes);
    assert_eq!(open(&BUILD, 0, &bytes).expect("a start").1, string);
    for other in [open(&[6; 32], 0, &bytes), open(&BUILD, 1, &bytes), open(&BUILD, 0, &[1; 64])] {
        assert!(other.expect("a start").1 != string);
    }
}
