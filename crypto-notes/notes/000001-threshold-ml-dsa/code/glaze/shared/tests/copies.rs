//! Copies of one signer beside good ones. The first three plays and that of a second commitment fail in the bound form, and show a secret in the plain
//! form or with the rule left out. The signers at places 1 and 3 are corrupt, the one at place 0 is copied, and those at places
//! 2 and 4 are good.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
use common::Source;
use common::bound::{Run, Step, bind, passing, pool_on, ready, ready_as, reveal};
use common::rig::{self, CTX, MSG, small};
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort::{Malformed, Refused, Test};
use pingo::bound::{Form, Pool};
use pingo::engine::{Coins, Layout};
use pingo::field::Fe;
use pingo::lab::{Cheat, Lie};
use pingo::names::{self, SD};
use pingo::params::DIM;
use pingo::wire::{self, Reader};
use pingo::{hash, stream};

/// The gate of a place for place 0 on a content.
fn gate(from: usize, ct: &[u8; 64]) -> Vec<u8> {
    let (key, mut out) = (&small()[from], vec![0; 32]);
    let input = names::input(ct, &[key.set()[from], key.set()[0]]);
    stream::one("pingo/gate", &key.pairs[0], key.pair(0), &input).squeeze(&mut out);
    out
}

fn xor(parts: &[&[u8]]) -> Vec<u8> {
    (0..parts[0].len()).map(|i| parts.iter().fold(0, |x, p| x ^ p[i])).collect()
}

/// The content that a request of Reveal to an active signer of block 0 names.
fn content(run: &Run, request: &[u8]) -> [u8; 64] {
    let ([pid, _, tr], mu) =
        (run.coordinator.names(), mldsa::hash::mu(&small()[0].group().public.tr, CTX, MSG));
    names::content(tr, 0, &mu.unwrap(), &request[2..194], &names::sum(pid, 0, &request[194..]))
}

/// Rule 2. A copy from after Commit binds another padded sum and is handed the seeds that have shown.
#[test]
fn a_copy_scores_on_no_second_content() {
    let mut run = passing();
    let (mut s, each) = run.before_reveal(0);
    let mut copy = run.at(0).copy();
    let sent = run.all(&reveal(), &each).unwrap();
    let first = run.coordinator.revealed(&mut s, &sent).unwrap();
    let scores = run.active(0, &Step::Score, &first).unwrap();
    let mut other = each[0].clone();
    other[200] ^= 1;
    copy.step(&reveal(), &other).unwrap();
    let (ct, end) = (content(&run, &other), 2 + 3 * SD);
    assert_eq!(gate(2, &content(&run, &each[0])), sent[2][..32]);
    let with = |sum: &[u8]| [&first[0][..end], sum].concat();
    let (one, three) = (gate(1, &ct), gate(3, &ct));
    let old = xor(&[&one, &three, &sent[2][..32], &sent[4][..32]]);
    let short = [xor(&[&one, &three, &gate(2, &ct)]), xor(&[&one, &three, &gate(4, &ct)])];
    for sum in [&first[0][end..], &xor(&[&one, &three]), &old, &short[0], &short[1], &[0; 32]] {
        assert_eq!(copy.copy().step(&Step::Score, &with(sum)).err(), Some(Test));
    }
    // With no good signer, or with the test left out, it scores again under the old masks.
    let all = xor(&[&one, &three, &gate(2, &ct), &gate(4, &ct)]);
    let again = copy.copy().step(&Step::Score, &with(&all)).unwrap();
    copy.pool.cheat(Cheat { no_gates: true, ..Cheat::default() });
    assert!(again != scores[0] && copy.step(&Step::Score, &with(&old)) == Ok(again));
    // So does a copy in the plain form.
    let (mut plain, mut twin) = (rig::passing(), rig::passing());
    let request = plain.before_score(0).1;
    let scores = plain.scores(0, &request).unwrap();
    let mut other = twin.before_reveal(0).1.swap_remove(0);
    other[200] ^= 1;
    twin.reveal(0, &other, CTX, MSG).unwrap();
    let fresh = twin.seeds.get("score", 0, 0);
    assert_ne!(twin.at(0).score(&request, &fresh).unwrap(), scores[0]);
}

/// How far apart the masked directions of two proofs lie, if both can be read.
fn apart(one: &[u8], two: &[u8]) -> Option<f64> {
    let (d, layout) = (&small()[0].group().d, Layout { blocks: 2, attempts: 2 });
    let (sizes, extra) = (names::bound::sizes(one.len() > names::proof_len(d, layout)).0, d.extra);
    let read =
        |p: &[u8]| wire::unpack_masked(&p[96..96 + wire::masked_len(&sizes, extra)], &sizes, extra).ok();
    let (x, y) = (read(one)?, read(two)?);
    Some((0..DIM).map(|i| ((x[i] - y[i]) as f64).powi(2)).sum::<f64>().sqrt())
}

fn shows(one: &[u8], two: &[u8]) -> bool {
    apart(one, two).is_some_and(|x| (x / 8192.0 - 2f64.sqrt()).abs() < 0.3)
}

/// Rule 3. A copy from after Score proves a second attempt of the block.
#[test]
fn a_second_proof_stays_sealed() {
    let mut run = passing();
    let (mut s, scores) = run.scored(0);
    let each = run.coordinator.scored_from(&mut s, &scores, 0).unwrap().unwrap().1;
    let sent = run.all(&Step::Prove, &each).unwrap();
    let first = run.coordinator.unsealed(&s, &sent).unwrap();
    let each = run.coordinator.scored_from(&mut s, &scores, 1).unwrap().unwrap().1;
    let mut copies: Vec<_> = (0..5).map(|p| run.at(p).copy_before(1)).collect();
    let all: Vec<_> = (0..5).map(|p| copies[p].step(&Step::Prove, &each[p]).unwrap()).collect();
    for good in [2, 4] {
        assert_eq!(run.at(good).step(&Step::Prove, &each[good]).err(), Some(Refused));
    }
    // The coordinator has the passes of the good signers on the first attempt alone.
    for missing in [&[2, 4][..], &[2], &[4]] {
        let seen: Vec<_> =
            (0..5).map(|p| if missing.contains(&p) { &sent[p] } else { &all[p] }.clone()).collect();
        assert!(!shows(&first[0], &run.coordinator.unsealed(&s, &seen).unwrap()[0]));
    }
    assert!(
        !shows(&first[0], &all[0][64..])
            && !shows(&first[0], &xor(&[&first[0], &sent[0][64..], &all[0][64..]]))
    );
    // With no good signer the two proofs show the difference of two directions, as one copy does in the plain form.
    assert!(shows(&first[0], &run.coordinator.unsealed(&s, &all).unwrap()[0]));
    let plain = |from| {
        let mut run = rig::passing();
        let request = run.before_prove(0, from).unwrap().2;
        run.at(0).prove(&request).unwrap()
    };
    assert!(shows(&plain(0), &plain(1)));
    // The copy answers only if it is handed its salt. With the salt from its own copy it answers on any.
    let mut request = run.coordinator.proved(&mut s, &all).unwrap().unwrap().swap_remove(0);
    assert!(copies[0].copy().step(&Step::Answer, &request).is_ok());
    *request.last_mut().unwrap() ^= 1;
    assert_eq!(copies[0].copy().step(&Step::Answer, &request).err(), Some(Test));
    copies[0].pool.cheat(Cheat { own_salt: true, ..Cheat::default() });
    assert!(copies[0].step(&Step::Answer, &request).is_ok());
}

/// Rule 1. Copies on one content send one score and one proof. With new bytes at Score a few runs give both roundings,
/// and the second proof opens under the same passes.
#[test]
fn a_copy_gives_one_score_and_one_proof() {
    let mut run = passing();
    let (mut s, mut scores) = run.scored(0);
    let each = run.coordinator.scored_from(&mut s, &scores, 0).unwrap().unwrap().1;
    let mut sent = run.all(&Step::Prove, &each).unwrap();
    let first = run.coordinator.unsealed(&s, &sent).unwrap().swap_remove(0);
    run.at(0).copy();
    let log = run.at(0).log.clone().unwrap();
    let second = (0..64).find_map(|byte| {
        let mut copy = run.at(0).copy_before(2);
        copy.pool.cheat(Cheat { bytes: Some([byte; 32]), ..Cheat::default() });
        let other = copy.step(&Step::Score, &log[log.len() - 2].1).unwrap();
        let call = [&each[0][..4], &other[..2], &each[0][6..]].concat();
        (other[..2] != scores[0][..2]).then(|| (other, copy.step(&Step::Prove, &call).unwrap()))
    });
    (scores[0], sent[0]) = second.expect("both roundings");
    run.coordinator.scored_from(&mut s, &scores, 0).unwrap();
    let second = run.coordinator.unsealed(&s, &sent).unwrap().swap_remove(0);
    assert!(apart(&first, &second) == Some(0.0) && first != second);
}

/// A copy on a false polynomial through its own point holds another tr. Its seed is another one, so the true seed
/// opens none of its cells, and it never scores.
#[test]
fn a_copy_on_a_false_toss_shows_nothing() {
    let mut run = ready_as(Form::Bound, 2, 2, Source::Middle(0));
    let mut copy = run.at(0).copy_before(1);
    let log = run.at(0).log.clone().unwrap();
    let (Step::Dealt(masked), mut toss) = (log[1].0.clone(), log[3].1.clone()) else { panic!("the steps") };
    let read = |c: usize| Reader::new(&toss[32 * c..]).field().unwrap();
    let (low, high) = (read(0) - Fe::ONE, read(1) + Fe::ONE);
    toss[..64].copy_from_slice(&[low.encode(), high.encode()].concat());
    copy.step(&Step::Ready, &toss).unwrap();
    let other = copy.step(&Step::Commit, &[0, 0]).unwrap();
    let (mut s, mut each) = run.before_reveal(0);
    let sent = run.all(&reveal(), &each).unwrap();
    let request = run.coordinator.revealed(&mut s, &sent).unwrap().swap_remove(0);
    let ([pid, lst, tr], sd) = (run.coordinator.names(), request[2..2 + SD].try_into().unwrap());
    let false_tr = names::turn(lst, &Coins { masked, digest: [0; 64] }, &toss);
    let cm = |tr| names::bound::commit(pid, tr, 0, 0, &sd, 2).0;
    assert!(cm(tr) == each[0][2..66] && cm(&false_tr) != other[..64] && cm(tr) != other[..64]);
    let name = [&names::input(pid, &[0, 0])[..], tr].concat();
    assert_eq!(cm(tr), hash::digest("pingo/commit", &[&name, &sd]));
    each[0][2..66].copy_from_slice(&other[..64]);
    copy.step(&reveal(), &each[0]).unwrap();
    assert_eq!(copy.step(&Step::Score, &request).err(), Some(Test));
}

/// A start on the same bytes runs the old pool again on the engine and sends the same messages, which copy tests. On
/// other bytes the old list is refused.
#[test]
fn a_repeat_at_name_sends_the_old_bytes() {
    let mut run = ready(2, 6, Source::Engine);
    run.commits(0);
    (0..5).for_each(|p| drop(run.at(p).copy()));
    let (request, layout) = ([names::request(&run.set, run.layout), vec![0; 32]].concat(), run.layout);
    let mut other = Pool::name(&run.at(0).key, &request, layout, &[1; 64]).unwrap().0;
    assert_eq!(other.start(&run.at(0).log.as_ref().unwrap()[0].1).err(), Some(Refused));
}

/// All signers repeat their bytes of Name. New bytes of the coordinator name a new pool. Under the old request the pool
/// comes again, and new bytes at Commit still give new nonces. Only a repeat at each call gives the old ones.
#[test]
fn a_repeat_by_all_needs_all_old_bytes() {
    let (keys, layout) = (bind(small()), Layout { blocks: 1, attempts: 2 });
    let commits = |asked, later| {
        let (meter, seeds) = (&mut Meter::new(7), Seeds::Fixed("rig"));
        let mut run = pool_on(meter, &keys, layout, Source::Engine, seeds, [0, asked], true).unwrap();
        let list = run.at(0).log.as_ref().unwrap()[0].1.clone();
        (0..5).for_each(|p| run.at(p).source.1 = later);
        (list, *run.coordinator.names()[0], run.commits(0))
    };
    let (first, again, asked, later) = (commits(0, 0), commits(0, 0), commits(1, 0), commits(0, 1));
    assert!(first == again && first.0 == asked.0 && first.1 != asked.1 && first.1 == later.1);
    assert!((0..3).all(|a| first.2[a][..64] != asked.2[a][..64] && first.2[a][..64] != later.2[a][..64]));
}

/// A copy from before Commit draws on new bytes, and holds another cm. It finds no place in the content that the good
/// signers have bound, and it scores on no other. With the test of the own cm left out, it scores under the old masks.
#[test]
fn a_second_commitment_never_scores() {
    let mut run = passing();
    let mut copy = run.at(0).copy();
    copy.source.1 = 1;
    let other = copy.step(&Step::Commit, &[0, 0]).unwrap();
    let (mut s, mut each) = run.before_reveal(0);
    let sent = run.all(&reveal(), &each).unwrap();
    let request = run.coordinator.revealed(&mut s, &sent).unwrap().swap_remove(0);
    let scores = run.at(0).step(&Step::Score, &request).unwrap();
    assert_eq!(copy.copy().step(&reveal(), &each[0]).err(), Some(Refused));
    let mut same = |source| {
        let mut loose = run.at(0).copy_before(3);
        loose.source.1 = source;
        loose.pool.cheat(Cheat { any_cm: true, ..Cheat::default() });
        loose.step(&Step::Commit, &[0, 0]).unwrap();
        loose.step(&reveal(), &each[0]).unwrap();
        loose.step(&Step::Score, &request).unwrap() == scores
    };
    // Under late binding the latent reads tr and the draws of Roots alone, so new nonces keep the old scores.
    assert_eq!((1..7).all(&mut same), run.group.form() == Form::Late);
    each[0][2..66].copy_from_slice(&other[..64]);
    copy.step(&reveal(), &each[0]).unwrap();
    assert_eq!(copy.step(&Step::Score, &request).err(), Some(Test));
}

/// The corrupt signer at place 1 commits to its cells under another sd, so cells and message stay and the content
/// moves. A copy that is let past the gates rounds its scores on new draws.
#[test]
fn the_draws_of_score_read_the_content() {
    let mut run = ready(1, 32, Source::Middle(0));
    let (mut s, mut each) = run.before_reveal(0);
    let mut copy = run.at(0).copy();
    let sent = run.all(&reveal(), &each).unwrap();
    let mut request = run.coordinator.revealed(&mut s, &sent).unwrap().swap_remove(0);
    let scores = run.at(0).step(&Step::Score, &request).unwrap();
    let [pid, _, tr] = run.coordinator.names();
    let commit = |sd: &[u8]| names::bound::commit(pid, tr, 0, run.set[1], sd.try_into().unwrap(), 32);
    let (old, new) = (commit(&request[2 + SD..2 + 2 * SD]), commit(&[5; SD]));
    let mut cells = wire::unpack(&each[0][194..], 10, old.1.len()).unwrap();
    (0..cells.len()).for_each(|x| cells[x] = (cells[x] + 1024 - old.1[x] + new.1[x]) & 1023);
    each[0].truncate(194);
    wire::pack(&cells, 10, &mut each[0]);
    each[0][66..130].copy_from_slice(&new.0);
    request[2 + SD..2 + 2 * SD].fill(5);
    copy.pool.cheat(Cheat { no_gates: true, ..Cheat::default() });
    copy.step(&reveal(), &each[0]).unwrap();
    let again = copy.step(&Step::Score, &request).unwrap();
    let score = |x: &[u8]| u16::from_le_bytes([x[0], x[1]]);
    let moves = scores.chunks(2).zip(again.chunks(2)).map(|(x, y)| score(x).wrapping_sub(score(y)) & 8191);
    assert!(again != scores && moves.into_iter().all(|m| [0, 1, 8191].contains(&m)));
}

/// A copy gets other last replies of the engine. Each word counts alone, and two changes of one bit do not cancel.
#[test]
fn the_verdict_of_the_engine_reads_each_word() {
    let mut run = ready(1, 2, Source::Engine);
    let log = run.at(0).log.clone().unwrap();
    let at = log.iter().position(|x| matches!(x.0, Step::Roots)).unwrap();
    for (one, two) in [(0, 4), (0, 8), (3, 31), (12, 28)] {
        let mut reply = log[at].1.clone();
        reply[one] ^= 1;
        reply[two] ^= 1;
        assert_eq!(run.at(0).copy_before(log.len() - at).step(&Step::Roots, &reply).err(), Some(Test));
    }
    for word in 0..8 {
        let mut reply = log[at].1.clone();
        reply[4 * word] ^= 1;
        let got = run.at(0).copy_before(log.len() - at).step(&Step::Roots, &reply).err();
        assert_eq!(got, Some(Test), "{word}");
    }
    assert!(run.at(0).copy_before(log.len() - at).step(&Step::Roots, &log[at].1).is_ok());
}

/// One copy slips in Score and seals zeros, and a sound copy seals its proof of the same attempt, which no good signer
/// has passed. The two replies lie under two streams.
#[test]
fn a_refusal_opens_no_seal() {
    let mut run = passing();
    let (mut s, scores) = run.scored(0);
    let each = run.coordinator.scored_from(&mut s, &scores, 1).unwrap().unwrap().1;
    let log = run.at(0).log.clone().unwrap();
    let mut replies = Vec::new();
    for lie in [Lie::Slip(3), Lie::Long] {
        let mut copy = run.at(0).copy_before(1);
        copy.pool.cheat(Cheat { lie, ..Cheat::default() });
        let other = copy.step(&Step::Score, &log[log.len() - 1].1).unwrap();
        replies.push(copy.step(&Step::Prove, &[&each[0][..4], &other[2..], &each[0][6..]].concat()).unwrap());
    }
    let sent = run.all(&Step::Prove, &each).unwrap();
    let proof = run.coordinator.unsealed(&s, &sent).unwrap().swap_remove(0);
    assert!(
        replies
            .iter()
            .all(|r| r[..64] == sent[0][..64] && xor(&[&r[64..96], &sent[0][64..96]]) != proof[..32])
    );
}

/// A signer whose entries miss an equation or a length seals zeros of the same length, and answers on no salt.
#[test]
fn a_failed_test_seals_zeros() {
    for (lie, good) in [(Lie::Slip(3), false), (Lie::Long, false), (Lie::Slip(0), true)] {
        let mut run = passing();
        run.at(1).pool.cheat(Cheat { lie, own_salt: true, ..Cheat::default() });
        let (mut s, each) = run.before_prove(0);
        let sent = run.all(&Step::Prove, &each).unwrap();
        let proofs = run.coordinator.unsealed(&s, &sent).unwrap();
        assert!(sent[1].len() == sent[0].len() && sent[1][64..].iter().any(|&x| x != 0));
        assert_eq!(proofs[1].iter().all(|&x| x == 0), !good);
        assert_eq!(run.coordinator.proved(&mut s, &sent).unwrap().is_some(), good);
        let mut seen = sent.clone();
        seen[1][64] ^= 1;
        let each = run.coordinator.proved(&mut s, &seen).unwrap().unwrap();
        assert_eq!(run.at(1).step(&Step::Answer, &each[1]).err(), (!good).then_some(Test));
    }
}

/// A request that is too short for the plain step, and yet ends in a salt that passes, uses the block up.
#[test]
fn a_short_answer_uses_the_block_up() {
    let mut run = passing();
    run.at(1).pool.cheat(Cheat { own_salt: true, ..Cheat::default() });
    run.before_answer(0);
    assert!(run.at(1).copy().pool.ahead(0).is_ok());
    assert_eq!(run.at(1).step(&Step::Answer, &[0; 33]).err(), Some(Malformed));
    assert_eq!(run.at(1).pool.ahead(0).err(), Some(Refused));
}

/// A false score opens no lock in this form either.
#[test]
fn false_scores_open_no_lock() {
    for lie in [Lie::None, Lie::Shift(300), Lie::NoGap(300), Lie::Product(300), Lie::MaskBit(300)] {
        let mut run = passing();
        run.at(1).pool.cheat(Cheat { lie, ..Cheat::default() });
        let end = run.whole(0);
        assert!(if lie == Lie::None { end.all() } else { end.none() }, "{lie:?}");
    }
}

/// A void rotation at the own place stops the call before any pass leaves, also if the listed scores pass.
#[test]
fn a_void_attempt_gets_no_pass() {
    let mut call = passing().before_prove(0).1.swap_remove(1);
    let mut twin = passing();
    twin.scored(0);
    assert!(call[2] == 0 && twin.at(1).step(&Step::Prove, &call).is_ok());
    let mut run = passing();
    run.at(1).pool.cheat(Cheat { void: Some((0, 0, small()[1].set()[1])), ..Cheat::default() });
    assert_eq!(run.scored(0).1[1][..2], [0, 0]);
    // The own score is listed as zero, and the first score takes its value on, so that the sum stays.
    let sum = (u16::from_le_bytes([call[4], call[5]]) + u16::from_le_bytes([call[6], call[7]])) & 8191;
    call[4..8].copy_from_slice(&[sum.to_le_bytes(), [0, 0]].concat());
    assert_eq!(run.at(1).step(&Step::Prove, &call).err(), Some(Refused));
}
