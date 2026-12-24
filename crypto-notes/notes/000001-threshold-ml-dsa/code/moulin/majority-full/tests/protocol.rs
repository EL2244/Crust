//! Whole runs with honest parties, with cheating parties and with a cheating coordinator. Each refusal stands beside
//! a run that passes.
mod support;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

use harness::{Meter, Phase};
use moulin_majority_full::signer::*;
use support::{Group, Honest, Tap, assert_verifies, encode, parts};

/// Flips one bit in the message of a party, at a byte counted from the start or, if negative, from the end.
struct Lie(usize, u8, isize);

impl Tap for Lie {
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        if (round, from) == (self.0, Party::Old(self.1)) {
            let at = self.2.rem_euclid(message.len() as isize) as usize;
            message[at] ^= 1;
        }
    }
}

/// Changes the common part of the reply that one party gets.
struct Bend(usize, u8, fn(&mut Vec<u8>));

impl Tap for Bend {
    fn replied(&mut self, round: usize, to: Party, common: &mut Arc<Vec<u8>>, _: &mut Vec<u8>) {
        if (round, to) == (self.0, Party::Old(self.1)) {
            self.2(Arc::make_mut(common));
        }
    }
}

fn keyed(t: u8, n: u8, name: &str) -> (Group, GroupKey, Meter) {
    let (mut group, mut meter) = (Group::replayable(t, n, name), Meter::new(2 * n as usize));
    let key = group.key(&mut meter);
    (group, key, meter)
}

fn approved(group: &mut Group, key: &GroupKey, text: &[u8]) -> Message {
    let message = Message::new(b"test", text).unwrap();
    group.approve(key, &message);
    message
}

/// Signs with one batch after another until an attempt passes.
fn signs(group: &mut Group, meter: &mut Meter, key: &GroupKey, parties: &[u8], packing: Option<[u8; 2]>) {
    let message = approved(group, key, b"text");
    for _ in 0..8 {
        let mut batch = group.preprocess(meter, key, parties, 4, packing, &mut Honest).unwrap();
        if let Some(signature) = group.sign(meter, &mut batch, 4, &message, &mut Honest).unwrap().pop() {
            assert_verifies(key, b"test", b"text", &signature);
            let public = key.public_key().as_bytes();
            return harness::stock::assert_refused(public, b"test", b"other", signature.as_bytes());
        }
    }
    panic!("32 honest attempts gave no signature");
}

#[test]
fn any_t_or_more_parties_sign_in_the_stated_rounds() {
    let (mut group, key, mut meter) = keyed(3, 5, "sets");
    for parties in [&[1, 2, 3][..], &[2, 4, 5], &[1, 2, 3, 4, 5]] {
        signs(&mut group, &mut meter, &key, parties, None);
    }
    let each = |phase| meter.of(phase).rounds as f64 / meter.of(phase).begun as f64;
    assert_eq!(each(Phase::Offline), 19.0);
    assert!(
        each(Phase::Keygen) % 27.0 == 1.0 && each(Phase::Online) <= 6.0,
        "28 rounds, and 27 for a refused key"
    );
    let short = group.preprocess(&mut meter, &key, &[1, 2], 4, None, &mut Honest);
    assert_eq!(short.err().map(|failure| failure.error), Some(Error::BadBatch));
}

#[test]
fn a_packed_batch_signs_among_its_signers() {
    let (mut group, key, mut meter) = keyed(7, 10, "packed");
    let mut plan = Plan::new(10, 7, 4).unwrap();
    let pick = plan.pick(&Vec::from_iter(1..=10)).unwrap();
    let (parties, k, w) = plan.widen(&pick);
    assert_eq!((parties.len(), k, w), (9, 2, 7));
    signs(&mut group, &mut meter, &key, &parties, Some([2, 7]));
    assert_eq!(meter.of(Phase::Offline).rounds, 20 * meter.of(Phase::Offline).begun);
    assert!(group.nodes[7].batch.is_none() && meter.of(Phase::Online).sent[7] == 0, "a helper keeps nothing");
    for node in &mut group.nodes[7..9] {
        assert_eq!(
            node.signer.disclose(node.run.unwrap()).err(),
            Some(Error::NoSuchRun),
            "its run has ended"
        );
    }
    let crowded = group.preprocess(&mut meter, &key, &parties[..8], 4, Some([2, 7]), &mut Honest);
    assert_eq!(crowded.err().map(|failure| failure.error), Some(Error::BadBatch));
}

#[test]
fn a_reshared_key_signs_under_the_same_public_key() {
    let (mut old, key, mut meter) = keyed(3, 4, "old");
    let mut new = old.replayable_later(5, 6, "new");
    let spoiled = old.reshare(&mut Meter::new(10), &key, &[1, 3, 4], &mut new, &mut Lie(4, 3, 0));
    assert_eq!(spoiled.err().map(|failure| failure.error), Some(Error::RowsDiffer));
    assert!(new.disks.iter().all(|disk| disk.lacks(&new.committee.hash())), "a failed run stores nothing");
    let reports = old.reshare(&mut Meter::new(10), &key, &[1, 3, 4], &mut new, &mut Honest).unwrap();
    let moved = new.certify(&reports, Some(&key));
    assert_eq!(moved.public_key(), key.public_key());
    signs(&mut new, &mut Meter::new(6), &moved, &[1, 2, 4, 5, 6], None);
    signs(&mut old, &mut meter, &key, &[2, 3, 4], None);
}

#[test]
fn a_lie_before_the_commit_point_is_replayed_and_its_sender_identified() {
    let (mut group, key, mut meter) = keyed(3, 5, "early");
    for (round, byte) in [(3, 0), (4, -1), (6, 0), (10, 0), (11, 0), (12, 0), (16, 0)] {
        let failed = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Lie(round, 2, byte));
        let found = failed.err().expect("the batch fails").finding;
        assert_eq!((found.cheaters, found.pairs), (vec![2], vec![]), "round {round}");
    }
    signs(&mut group, &mut meter, &key, &[1, 2, 3], None);
}

/// Party 2 lies in round 6, and party 3 gives its disclosure so many bytes.
struct Resized(Option<usize>);

impl Tap for Resized {
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        Lie(6, 2, 0).sent(round, from, message);
    }
    fn disclosed(&mut self, _: usize, from: Party, message: &mut Vec<u8>) {
        if let (Party::Old(3), Some(length)) = (from, self.0) {
            assert_ne!(message.len(), length);
            message.resize(length, 0);
        }
    }
}

#[test]
fn a_disclosure_of_another_length_identifies_its_sender() {
    let (mut group, key, mut meter) = keyed(3, 5, "disclosures");
    let whole = 64 * (8 + 2);
    for length in [None, Some(0), Some(64), Some(whole - 1), Some(whole + 1), Some(2 * whole)] {
        let failed = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Resized(length));
        let found = failed.err().expect("the batch fails").finding;
        let cheater = if length.is_some() { 3 } else { 2 };
        assert_eq!((found.cheaters, found.pairs), (vec![cheater], vec![]), "{length:?}");
    }
}

#[test]
fn a_false_tag_makes_a_dispute_pair() {
    let (mut group, key, mut meter) = keyed(3, 5, "tags");
    let failed = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Lie(17, 3, -1));
    let found = failed.err().expect("the batch fails").finding;
    assert_eq!((found.cheaters, found.pairs), (vec![], vec![(2, 3)]));
    let last = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Lie(19, 3, -1));
    assert_eq!(last.err().map(|failure| failure.error), Some(Error::EchoFailed));
}

/// Party 2 sends these bytes in round 5.
struct Answer(&'static [u8]);

impl Tap for Answer {
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        if (round, from) == (5, Party::Old(2)) {
            *message = self.0.to_vec();
        }
    }
}

#[test]
fn a_complaint_makes_a_pair_only_if_it_names_one_other_party_of_the_run() {
    let (mut group, key, mut meter) = keyed(3, 5, "complaints");
    for answer in [&[1][..], &[2], &[4], &[0], &[255], &[1, 1], &[]] {
        let failed = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Answer(answer));
        let found = failed.err().expect("the batch fails").finding;
        let blamed = if answer == [1] { (vec![], vec![(1, 2)]) } else { (vec![2], vec![]) };
        assert_eq!((found.cheaters, found.pairs), blamed, "{answer:?}");
    }
}

#[test]
fn a_complaint_of_a_signer_that_does_not_deal_gives_the_pair_alone() {
    // At 4 of 5 three parties deal and four sign. The last tag of party 5 in round 11 goes to party 4, which has no
    // field in round 12.
    let (mut group, key, mut meter) = keyed(4, 5, "no dealer");
    let failed = group.preprocess(&mut meter, &key, &[1, 2, 3, 4, 5], 4, Some([2, 4]), &mut Lie(11, 5, -1));
    let found = failed.err().expect("the batch fails").finding;
    assert_eq!((found.cheaters, found.pairs, found.silent), (vec![], vec![(4, 5)], vec![]));
}

#[test]
fn a_complaint_on_a_last_reply_counts_only_as_a_pair() {
    let (mut group, key, mut meter) = keyed(3, 5, "last complaints");
    let message = approved(&mut group, &key, b"text");
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 8, None, &mut Honest).unwrap();
    let left = batch.attempts_left();
    let ignored = |batch: &mut ReadyBatch| {
        for answer in [&[2][..], &[4], &[0], &[1, 1], &[]] {
            assert_eq!(batch.complaint(2, answer).err(), Some(Error::NoSuchRun), "{answer:?}");
        }
    };
    ignored(&mut batch);
    assert_eq!(batch.attempts_left(), left);
    group.sign(&mut meter, &mut batch, 1, &message, &mut Honest).unwrap();
    ignored(&mut batch);
    assert_eq!(batch.attempts_left(), left - 1);
    // The first pair ends the batch, and each other party may still complain on the same reply.
    let found = batch.complaint(1, &[3]).unwrap();
    assert_eq!((found.cheaters, found.pairs, batch.attempts_left()), (vec![], vec![(1, 3)], 0));
    assert_eq!(batch.complaint(1, &[2]).err(), Some(Error::NoSuchRun));
    ignored(&mut batch);
    let found = batch.complaint(2, &[1]).unwrap();
    assert_eq!((found.cheaters, found.pairs), (vec![], vec![(1, 2)]));
}

#[test]
fn a_signer_may_name_a_helper_on_the_last_reply() {
    let (mut group, key, mut meter) = keyed(3, 5, "last helper");
    let mut batch =
        group.preprocess(&mut meter, &key, &[1, 2, 3, 4, 5], 4, Some([2, 3]), &mut Honest).unwrap();
    assert_eq!(batch.complaint(4, &[1]).err(), Some(Error::NoSuchRun));
    assert_eq!(batch.complaint(1, &[6]).err(), Some(Error::NoSuchRun));
    assert_eq!(batch.complaint(1, &[4]).unwrap().pairs, [(1, 4)]);
}

#[test]
fn a_batch_takes_no_complaint_after_a_failed_signing_session() {
    let (mut group, key, mut meter) = keyed(3, 5, "late complaints");
    let message = approved(&mut group, &key, b"text");
    for lie in [None, Some(3), Some(1)] {
        let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3, 4], 8, None, &mut Honest).unwrap();
        let left = batch.attempts_left();
        // A false share in round 3 fails a test, and a false tag in round 1 brings a complaint.
        let at = if lie == Some(1) { -1 } else { 0 };
        let signed = group.sign(&mut meter, &mut batch, 1, &message, &mut Lie(lie.unwrap_or(0), 2, at));
        assert_eq!(signed.is_err(), lie.is_some());
        assert_eq!(batch.attempts_left(), if lie.is_some() { 0 } else { left - 1 });
        let late = batch.complaint(1, &[3]).map(|found| found.pairs);
        assert_eq!(late, if lie.is_some() { Err(Error::NoSuchRun) } else { Ok(vec![(1, 3)]) });
    }
}

/// Carries a run by hand from its first messages, until `stop` holds of a round's number and awaited parties or a
/// call fails. Party 2 flips a bit in round `lie`.
fn by_hand<Out: Outcome>(
    group: &mut Group,
    session: &mut Session<Out>,
    mut said: Vec<(Run, Vec<u8>)>,
    lie: usize,
    stop: impl Fn(usize, &[Party]) -> bool,
) -> Result<(), Error> {
    let mut round = 1;
    while !stop(round, &session.owing()) {
        let (mut replies, awaited) = (Vec::new(), session.owing());
        for (party, (_, message)) in (1..).zip(&mut said).filter(|said| awaited.contains(&Party::Old(said.0)))
        {
            if (round, party) == (lie, 2) {
                message[0] ^= 1;
            }
            replies.extend(session.take(party, message)?.unwrap_or_default());
        }
        if !session.owing().is_empty() {
            assert!(session.advance()?.is_none());
        }
        for ((party, reply), (run, message)) in replies.into_iter().zip(&mut said) {
            *message = match group.nodes[party as usize - 1].signer.step(*run, reply)? {
                Next::Send(next) | Next::Last(next) => next,
                _ => Vec::new(),
            };
        }
        round += 1;
    }
    Ok(())
}

#[test]
fn a_session_takes_no_complaint_after_a_failed_test() {
    let (mut group, key, mut meter) = keyed(3, 5, "late at a session");
    let message = approved(&mut group, &key, b"text");
    for lie in [false, true] {
        let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3, 4], 4, None, &mut Honest).unwrap();
        let (mut session, opening) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
        let open =
            |node: &mut support::Node| node.signer.open_signing(node.batch.unwrap(), &opening).unwrap();
        let said = group.nodes[..4].iter_mut().map(open).collect();
        let ran = by_hand(&mut group, &mut session, said, 3, |round, _| !lie && round == 3);
        assert_eq!(ran.is_err(), lie);
        let taken = session.take_complaint(1, &[3]);
        assert_eq!(taken, if lie { Err(Error::NoSuchRun) } else { Ok(()) });
        let found = session.finding(false);
        assert_eq!(found.pairs, if lie { vec![] } else { vec![(1, 3)] });
        assert_eq!(found.cheaters, if lie { vec![2] } else { vec![] });
    }
}

#[test]
fn a_session_takes_no_complaint_after_its_last_reply() {
    let (mut group, key, mut meter) = keyed(3, 5, "last at a session");
    let message = approved(&mut group, &key, b"text");
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
    let (mut session, opening) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
    let open = |node: &mut support::Node| node.signer.open_signing(node.batch.unwrap(), &opening).unwrap();
    let said = group.nodes[..3].iter_mut().map(open).collect();
    by_hand(&mut group, &mut session, said, 0, |_, awaited| awaited.is_empty()).unwrap();
    for answer in [&[][..], &[9], &[1]] {
        assert_eq!(session.take_complaint(2, answer), Err(Error::NoSuchRun), "{answer:?}");
    }
    assert!(session.advance().unwrap().is_some() && batch.attempts_left() > 0);
    let (mut session, task) = Session::batch(&key, &[1, 2, 3], 4, &mut group.source).unwrap();
    let said = group.nodes[..3].iter_mut().map(|node| node.signer.start(&task).unwrap()).collect();
    by_hand(&mut group, &mut session, said, 0, |_, awaited| awaited.is_empty()).unwrap();
    for answer in [&[][..], &[9], &[1]] {
        assert_eq!(session.take_complaint(2, answer), Err(Error::NoSuchRun), "{answer:?}");
    }
    let mut batch = session.advance().unwrap().expect("the batch is ready");
    assert!(batch.attempts_left() > 0);
    assert_eq!(batch.complaint(2, &[1]).unwrap().pairs, [(1, 2)]);
}

/// A batch among four parties of which three deal, as it waits for the messages of round 5, in which dealers alone
/// have a field.
fn before_a_round_of_dealers(group: &mut Group, key: &GroupKey) -> Session<ReadyBatch> {
    let (mut session, task) = Session::batch(key, &[1, 2, 3, 4], 4, &mut group.source).unwrap();
    let said = group.nodes[..4].iter_mut().map(|node| node.signer.start(&task).unwrap()).collect();
    by_hand(group, &mut session, said, 0, |round, _| round == 5).unwrap();
    session
}

#[test]
fn a_round_awaits_the_party_that_has_no_field_in_it() {
    let (mut group, key, _) = keyed(3, 5, "no field");
    let mut session = before_a_round_of_dealers(&mut group, &key);
    assert_eq!(session.owing(), [1, 2, 3, 4].map(Party::Old));
    let taken = [(1, 2), (2, 3), (3, 1), (4, 1)].map(|(from, on)| session.take_complaint(from, &[on]));
    assert_eq!(taken, [Ok(()), Ok(()), Ok(()), Err(Error::BadMessage)]);
    assert_eq!(session.finding(false).pairs, [(1, 2), (2, 3), (1, 3), (1, 4)]);
    for answer in [None, Some(&[][..]), Some(&[1]), Some(&[4]), Some(&[0, 0])] {
        let mut session = before_a_round_of_dealers(&mut group, &key);
        if let Some(answer) = answer {
            assert!(session.take(4, answer).unwrap().is_none(), "{answer:?}");
            assert_eq!(session.take(4, &[]).err(), Some(Error::NoSuchRun), "a party answers once");
        }
        let found = session.finding(true);
        let due = match answer {
            None => (vec![], vec![], vec![1, 2, 3, 4]),
            Some([]) => (vec![], vec![], vec![1, 2, 3]),
            Some([1]) => (vec![], vec![(1, 4)], vec![1, 2, 3]),
            _ => (vec![4], vec![], vec![1, 2, 3]),
        };
        assert_eq!((found.cheaters, found.pairs, found.silent), due, "{answer:?}");
    }
}

/// Counts the messages of each round, and the empty ones among them.
struct Counts(Vec<[usize; 2]>);

impl Tap for Counts {
    fn sent(&mut self, round: usize, _: Party, message: &mut Vec<u8>) {
        self.0.resize(round, [0; 2]);
        self.0[round - 1][0] += 1;
        self.0[round - 1][1] += message.is_empty() as usize;
    }
}

#[test]
fn each_party_that_is_still_in_a_run_sends_in_each_round() {
    let mut group = Group::replayable(3, 5, "all send");
    let reports = loop {
        let mut counts = Counts(Vec::new());
        match group.generate(&mut Meter::new(5), &mut counts) {
            Ok(reports) => {
                assert!(counts.0.len() == 28 && counts.0.iter().all(|count| count[0] == 5));
                assert_eq!(counts.0[3], [5, 2], "three parties deal");
                break reports;
            }
            Err(failure) => assert_eq!(failure.error, Error::KeyRefused),
        }
    };
    let (key, mut meter) = (group.certify(&reports, None), Meter::new(9));
    let mut counts = Counts(Vec::new());
    group.preprocess(&mut meter, &key, &[1, 2, 3, 4, 5], 4, Some([2, 3]), &mut counts).unwrap();
    let due = Vec::from_iter((1..=20).map(|round| if round <= 18 { 5 } else { 3 }));
    assert_eq!(Vec::from_iter(counts.0.iter().map(|count| count[0])), due, "helpers end at the commit point");
    let (mut new, mut counts) = (group.replayable_later(3, 4, "all send later"), Counts(Vec::new()));
    group.reshare(&mut meter, &key, &[1, 2, 3], &mut new, &mut counts).unwrap();
    assert_eq!(counts.0, [[7, 0], [7, 4], [7, 0], [7, 4], [7, 4], [7, 0], [4, 0]]);
}

#[test]
fn a_batch_that_fails_ends_its_live_signing_sessions() {
    type Live = Session<Vec<Signature>>;
    type Call<'a> = &'a dyn Fn(&mut Live, &[u8]) -> bool;
    let shown = |found: Finding| found.silent.len() + found.pairs.len() + found.cheaters.len();
    // Each call comes first on a session in which party 1 has sent its message, and gives whether it met a live run.
    let calls: [Call; 6] = [
        &|live, _| !live.owing().is_empty(),
        &|live, _| live.advance().is_ok(),
        &|live, third| live.take(3, third).is_ok(),
        &|live, _| live.take_complaint(2, &[1]).is_ok(),
        &|live, _| shown(live.finding(true)) > 0,
        &|live, _| shown(live.finding_by(true, |work| work())) > 0,
    ];
    let (mut group, key, mut meter) = keyed(3, 5, "live sessions");
    let message = approved(&mut group, &key, b"text");
    for (fails, call) in [None, Some(false), Some(true)].into_iter().flat_map(|x| calls.map(|call| (x, call)))
    {
        let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 8, None, &mut Honest).unwrap();
        let (mut other, _) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
        let (mut live, opening) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
        let open =
            |node: &mut support::Node| node.signer.open_signing(node.batch.unwrap(), &opening).unwrap().1;
        let said: Vec<_> = group.nodes[..3].iter_mut().map(open).collect();
        assert!(live.take(1, &said[0]).unwrap().is_none());
        // A late complaint on a last reply, or a deadline in another signing session.
        match fails {
            Some(false) => assert_eq!(batch.complaint(2, &[3]).unwrap().pairs, [(2, 3)]),
            Some(true) => assert_eq!(other.finding(true).silent, [1, 2, 3]),
            None => {}
        }
        assert_eq!(call(&mut live, &said[2]), fails.is_none());
        if fails.is_some() {
            assert_eq!(
                (live.take(2, &said[1]).err(), shown(live.finding(true))),
                (Some(Error::NoSuchRun), 0)
            );
        }
        group.drop_batch();
    }
}

#[test]
fn a_session_whose_last_round_was_whole_signs_after_its_batch_has_failed() {
    let (mut group, key, mut meter) = keyed(3, 5, "whole");
    let message = approved(&mut group, &key, b"text");
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 8, None, &mut Honest).unwrap();
    let (mut session, opening) = batch.signing::<Vec<Signature>>(8, &message).unwrap();
    let open = |node: &mut support::Node| node.signer.open_signing(node.batch.unwrap(), &opening).unwrap();
    let said = group.nodes[..3].iter_mut().map(open).collect();
    by_hand(&mut group, &mut session, said, 0, |_, awaited| awaited.is_empty()).unwrap();
    assert_eq!(batch.complaint(2, &[3]).unwrap().pairs, [(2, 3)]);
    assert!(!session.advance().unwrap().expect("the session is over").is_empty());
}

#[test]
fn the_plan_leaves_out_a_party_that_sends_false_shares_after_the_commit_point() {
    let (mut group, key, mut meter) = keyed(3, 5, "late");
    let message = approved(&mut group, &key, b"text");
    let mut plan = Plan::new(5, 3, 4).unwrap();
    for failures in 0.. {
        assert!(failures <= 2, "beside one cheater at most two sets fail");
        let pick = plan.pick(&[1, 2, 3, 4, 5]).unwrap();
        let signed = loop {
            let mut batch = group.preprocess(&mut meter, &key, &pick.parties, 4, None, &mut Honest).unwrap();
            match group.sign(&mut meter, &mut batch, 4, &message, &mut Lie(6, 2, 0)) {
                Ok(signatures) if signatures.is_empty() => continue,
                signed => break signed,
            }
        };
        match signed {
            Ok(signatures) => {
                assert_verifies(&key, b"test", b"text", &signatures[0]);
                assert!(failures > 0 && !pick.parties.contains(&2));
                break;
            }
            Err(failure) => plan.note(&failure.finding),
        }
    }
    assert_eq!(plan.identified(), [2]);
}

#[test]
fn a_plan_needs_the_bounds_of_a_committee() {
    assert!(Plan::new(5, 3, 4).is_some() && Plan::new(128, 128, 4).is_some());
    for (n, t) in [(5, 2), (5, 1), (5, 6), (129, 3)] {
        assert!(Plan::new(n, t, 4).is_none(), "{t} of {n}");
    }
}

#[test]
fn a_silent_party_is_left_out_and_not_identified() {
    let mut plan = Plan::new(5, 3, 32).unwrap();
    let first = plan.pick(&[1, 2, 3, 4, 5]).unwrap();
    assert_eq!((first.parties, first.attempts), (vec![1, 2, 3], 32));
    plan.note(&Finding { silent: vec![1], ..Finding::default() });
    let second = plan.pick(&[1, 2, 3, 4, 5]).unwrap();
    assert_eq!((second.parties, second.attempts), (vec![2, 3, 4], 4));
    assert!(plan.identified().is_empty());
    plan.signed();
    assert_eq!(plan.pick(&[1, 2, 3, 4, 5]).unwrap().attempts, 32);
}

#[test]
fn parties_refuse_a_coordinator_that_changes_its_replies() {
    let (mut group, key, mut meter) = keyed(3, 4, "coordinator");
    let mut ends = |round, bend| {
        let run = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Bend(round, 1, bend));
        run.err().map(|failure| (failure.error, failure.finding.pairs))
    };
    assert_eq!(ends(1, |_| {}), None);
    assert_eq!(ends(1, |common| common[0] ^= 1).unwrap().0, Error::OwnEntryChanged);
    assert_eq!(ends(3, |common| common.truncate(common.len() - 1)).unwrap().0, Error::BadEncoding);
    assert_eq!(ends(5, |common| common[..6].fill(0xff)).unwrap().0, Error::BadEncoding);
    // A party with another transcript than the others sees false tags at the next echo, and complains.
    let pairs = ends(2, |common| common[0] ^= 1).unwrap().1;
    assert!(!pairs.is_empty() && pairs.iter().all(|pair| pair.0 == 1));
}

/// Notes the length of party 1's message in each round.
struct Lengths(Vec<usize>);

impl Tap for Lengths {
    fn sent(&mut self, _: usize, from: Party, message: &mut Vec<u8>) {
        if from == Party::Old(1) {
            self.0.push(message.len());
        }
    }
}

#[test]
fn key_generation_reveals_the_stated_counts_of_values() {
    let (mut group, mut lengths) = (Group::replayable(3, 4, "counts"), Lengths(Vec::new()));
    _ = group.generate(&mut Meter::new(4), &mut lengths);
    let counts = [5764, 5758, 4540, 31, 12, 6, 6, 2, 84, 40, 20, 8, 2];
    assert_eq!(lengths.0[3..16], counts.map(|count: usize| (44 * count).div_ceil(8)));
}

#[test]
fn key_generation_stores_nothing_after_a_lie() {
    let mut group = Group::replayable(3, 4, "keygen");
    for round in [5, 20, 24, 26] {
        assert!(group.generate(&mut Meter::new(4), &mut Lie(round, 2, 0)).is_err(), "round {round}");
        assert!(group.disks.iter().all(|disk| disk.lacks(&group.committee.hash())));
    }
    group.key(&mut Meter::new(4));
    let again =
        group.nodes[0].signer.approve_key_generation(&group.committee.hash(), &group.committee.title());
    assert_eq!(again, Err(Error::KeyShareNameTaken));
}

#[test]
fn a_party_that_has_stored_a_share_joins_no_second_run_for_its_committee() {
    let mut old = Group::replayable(3, 4, "stored");
    let (committee, title) = (old.committee.hash(), old.committee.title());
    old.nodes[0].signer.approve_key_generation(&committee, &title).unwrap();
    let key = old.key(&mut Meter::new(4));
    let (_, task) = Session::key_generation(&old.committee).unwrap();
    let left = old.nodes[0].signer.key_generations_left();
    assert_eq!(old.nodes[0].signer.start(&task).err(), Some(Error::TaskRefused(Refusal::Other)));
    assert!(left > 0 && old.nodes[0].signer.key_generations_left() == left, "the refusal spends nothing");
    let mut new = old.replayable_later(3, 4, "stored after");
    let word = resharing_word(&title, &committee, &new.committee.hash(), key.key_hash());
    new.nodes[0].signer.approve_joining(&key, &committee, &new.committee, &word, 2).unwrap();
    let (_, task) = Session::resharing(&key, &[1, 2, 3], &new.committee).unwrap();
    assert!(new.nodes[0].signer.join(&task).is_ok(), "a party with no share joins");
    old.reshare(&mut Meter::new(8), &key, &[1, 2, 3], &mut new, &mut Honest).unwrap();
    assert_eq!(new.nodes[0].signer.resharings_left(&key, &new.committee)[1], 1);
    assert_eq!(new.nodes[0].signer.join(&task).err(), Some(Error::TaskRefused(Refusal::Other)));
}

#[test]
fn an_old_party_reshares_only_under_its_own_host_key() {
    let (old, key, _) = keyed(3, 4, "own key");
    let new = old.replayable_later(3, 4, "own key after");
    let (from, to) = (old.committee.hash(), &new.committee);
    let word = resharing_word(&to.title(), &from, &to.hash(), key.key_hash());
    let (_, task) = Session::resharing(&key, &[1, 2, 3], to).unwrap();
    let (_, batch) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    let replaced = HostSeed::generate(support::fixed("replaced".into())).unwrap();
    for (seed, own) in [(&old.seeds[0], true), (&replaced, false)] {
        let mut signer = Signer::new(seed, &old.committee, old.disks[0].clone(), support::fresh(), 0);
        signer.approve_resharing(&key, &from, to, &word, 1).unwrap();
        let refused = (!own).then_some(Error::TaskRefused(Refusal::Other));
        assert_eq!(signer.start(&task).err(), refused);
        assert_eq!(signer.resharings_left(&key, to)[0], !own as u64, "a refusal spends no approval");
        assert!(signer.start(&batch).is_ok(), "a batch needs the pairwise keys alone");
    }
}

#[test]
fn a_key_moves_only_to_a_higher_order_number() {
    let (mut old, key, _) = keyed(3, 4, "order");
    let later = old.replayable_later(3, 4, "order new");
    let (from, keys) = (old.committee.hash(), Vec::from_iter(later.committee.keys()));
    let (label, title) = (*old.committee.label(), old.committee.title());
    // The first 8 bytes count, low byte first, and the others do not.
    let order = u64::from_le_bytes(*label.first_chunk().unwrap());
    let with = |number: u64, rest: u8| {
        let mut label = [rest; 32];
        label[..8].copy_from_slice(&number.to_le_bytes());
        label
    };
    let labels = [order + 1, order + 255, order, order - 1, order - 255].map(|number| with(number, 255));
    for (label, higher) in labels.iter().zip([true, true, false, false, false]).chain([(&label, false)]) {
        let new = Committee::new(3, 32, &keys, label, &title).unwrap();
        let word = resharing_word(&title, &from, &new.hash(), key.key_hash());
        let refused = (!higher).then_some(Error::BadResharing);
        let signer = &mut old.nodes[0].signer;
        assert_eq!(signer.approve_resharing(&key, &from, &new, &word, 1).err(), refused);
        assert_eq!(signer.approve_joining(&key, &from, &new, &word, 1).err(), refused);
        assert_eq!(Session::resharing(&key, &[1, 2, 3], &new).err(), refused);
    }
    // One host key in both committees is refused too, at each pair of places.
    for (at, own) in (0..4).flat_map(|at| old.committee.keys().map(move |own| (at, own))).collect::<Vec<_>>()
    {
        let mut shared = keys.clone();
        shared[at] = own;
        let new = Committee::new(3, 32, &shared, &labels[0], &title).unwrap();
        let (word, refused) =
            (resharing_word(&title, &from, &new.hash(), key.key_hash()), Some(Error::BadResharing));
        assert_eq!(old.nodes[0].signer.approve_resharing(&key, &from, &new, &word, 1).err(), refused);
        assert_eq!(Session::resharing(&key, &[1, 2, 3], &new).err(), refused);
    }
}

#[test]
fn a_stuck_source_publishes_no_encapsulation_coins_as_a_nonce() {
    use ml_kem::EncapsulationKey1024;
    let (group, key, _) = keyed(3, 4, "purposes");
    let (committee, title) = (group.committee.hash(), group.committee.title());
    let (_, generate) = Session::key_generation(&group.committee).unwrap();
    let (_, batch) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    let other = group.committee.keys().nth(1).unwrap();
    let other = EncapsulationKey1024::new(other.as_bytes().try_into().unwrap()).unwrap();
    let process = |disk, count| {
        Signer::new(&group.seeds[0], &group.committee, disk, |out: &mut [u8]| out.fill(7), count)
    };
    let keying = |count| {
        let mut signer = process(Arc::new(support::Memory::default()), count);
        signer.approve_key_generation(&committee, &title).unwrap();
        signer.start(&generate).unwrap().1
    };
    assert_eq!(keying(0), keying(0), "the source is stuck, so one purpose repeats its draw");
    for (first, again) in (0..5).flat_map(|first| (0..5).map(move |again| (first, again))) {
        let (sent, nonce) = (keying(first), process(group.disks[0].clone(), again).start(&batch).unwrap().1);
        let coins: [u8; 32] = nonce[..32].try_into().unwrap();
        let rebuilt = other.encapsulate_deterministic(&coins.into()).0;
        assert!(sent[64..64 + rebuilt.len()] != rebuilt[..] && sent[..64] != nonce[..64], "{first} {again}");
    }
}

#[test]
fn an_attempt_serves_one_approved_message_once() {
    let (mut group, key, mut meter) = keyed(3, 4, "attempts");
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
    let (message, held) = (Message::new(b"test", b"text").unwrap(), group.nodes[0].batch.unwrap());
    let (_, opening) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
    assert_eq!(group.nodes[0].signer.open_signing(held, &opening).err(), Some(Error::Unapproved));
    group.approve(&key, &message);
    let signer = &mut group.nodes[0].signer;
    let (first, _) = signer.open_signing(held, &opening).unwrap();
    assert_eq!(signer.attempts_left(held), 3);
    assert_eq!(signer.open_signing(held, &opening).err(), Some(Error::SigningRefused));
    assert_eq!(signer.attempts_left(held), 3, "a refused opening leaves the batch");
    let mut changed = parts(opening.as_bytes());
    for list in [&[0][..], &[1, 4], &[2, 2, 1], &[2, 1], &[2, 0, 1]] {
        changed[1] = list;
        let opened = signer.open_signing(held, &Opening::received(encode(&changed)));
        assert_eq!((opened.err(), signer.attempts_left(held)), (Some(Error::SigningRefused), 3), "{list:?}");
    }
    let (_, next) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
    assert!(signer.open_signing(held, &next).is_ok());
    assert_eq!(signer.disclose(first).err(), Some(Error::EndRefused), "the first session still lived");
}

/// A meter that loses party 1's message of this number, from 1, and all after it. The party awaits a reply.
fn losing(number: usize) -> Meter {
    let (mut meter, mut count) = (Meter::new(4), 0);
    meter.tamper(move |hop, message| {
        count += (hop.from_party && hop.party == 0) as usize;
        (count != number).then_some(message)
    });
    meter
}

#[test]
fn a_party_discloses_only_between_the_run_identifier_and_the_commit_point() {
    let (mut group, key, mut meter) = keyed(3, 4, "disclose");
    // Message 17 is the echo committed.
    for sent in [1, 2, 16, 17, 18, 19] {
        assert!(group.preprocess(&mut losing(sent), &key, &[1, 2, 3], 4, None, &mut Honest).is_err());
        let (run, signer) = (group.nodes[0].run.unwrap(), &mut group.nodes[0].signer);
        let due = if (2..17).contains(&sent) { Ok(64 * (8 + 2)) } else { Err(Error::EndRefused) };
        assert_eq!(signer.disclose(run).map(|disclosed| disclosed.len()), due, "after message {sent}");
        assert_eq!(signer.disclose(run).err(), Some(Error::NoSuchRun), "End ends the run");
    }
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
    let (held, message) = (group.nodes[0].batch.unwrap(), approved(&mut group, &key, b"text"));
    assert_eq!(group.nodes[0].signer.disclose(held.run()).err(), Some(Error::NoSuchRun));
    assert!(group.sign(&mut losing(2), &mut batch, 1, &message, &mut Honest).is_err());
    let (run, signer) = (group.nodes[0].run.unwrap(), &mut group.nodes[0].signer);
    assert_eq!(signer.disclose(run).err(), Some(Error::EndRefused), "a signing session discloses nothing");
    let mut fresh = Group::replayable(3, 4, "disclose a key");
    assert!(fresh.generate(&mut losing(5), &mut Honest).is_err());
    let (run, signer) = (fresh.nodes[0].run.unwrap(), &mut fresh.nodes[0].signer);
    assert_eq!(signer.disclose(run).err(), Some(Error::EndRefused), "key generation discloses nothing");
}

/// Notes the round and the length of each message.
struct Sent(Vec<(usize, usize)>);

impl Tap for Sent {
    fn sent(&mut self, round: usize, _: Party, message: &mut Vec<u8>) {
        self.0.push((round, message.len()));
    }
}

/// Two challenges on one nonce would give the key, so no share may leave unless all signers hold one opening.
#[test]
fn honest_parties_that_are_shown_different_openings_send_no_share() {
    let (mut group, key, mut meter) = keyed(3, 4, "split");
    let (first, second) =
        (approved(&mut group, &key, b"pay alice"), approved(&mut group, &key, b"pay mallo"));
    for shown in [&first, &second] {
        let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 4, None, &mut Honest).unwrap();
        let (mut split, mut sent, text) = (Meter::new(4), Sent(Vec::new()), shown.as_bytes().to_vec());
        split.tamper(move |hop, message| match (hop.step, hop.party, hop.from_party) {
            (0, 2, false) => Some(encode(&[parts(&message)[0], parts(&message)[1], &text])),
            _ => Some(message),
        });
        let signed = group.sign(&mut split, &mut batch, 4, &first, &mut sent);
        if shown == &first {
            assert!(signed.is_ok() && sent.0.len() >= 9);
        } else {
            // After the echo of round 1, each party sends the one byte of a complaint and drops the batch.
            assert_eq!(sent.0[3..], [(2, 1); 3]);
            assert!(group.nodes[..3].iter().all(|node| node.signer.attempts_left(node.batch.unwrap()) == 0));
            // Each complaint gives one pair: 1 and 2 name 3, and 3 names 1.
            assert_eq!(signed.err().unwrap().finding.pairs, [(1, 3), (2, 3), (1, 3)]);
        }
    }
}

/// A lie, after which the coordinator replays the parties on several threads.
struct Threads(Lie);

impl Tap for Threads {
    fn sent(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        self.0.sent(round, from, message);
    }
    fn threads(&self) -> bool {
        true
    }
}

#[test]
fn a_replay_on_several_threads_finds_the_same_cheater() {
    let (mut group, key, mut meter) = keyed(3, 5, "threads");
    for (round, cheater) in [(3, 1), (6, 3), (12, 4), (16, 5)] {
        let mut found = |tap: &mut dyn Tap| {
            let failed = group.preprocess(&mut meter, &key, &[1, 3, 4, 5], 4, None, tap);
            let found = failed.err().expect("the batch fails").finding;
            (found.cheaters, found.pairs, found.silent)
        };
        let alone = found(&mut Lie(round, cheater, 0));
        assert_eq!(alone, (vec![cheater], vec![], vec![]), "round {round}");
        assert_eq!(found(&mut Threads(Lie(round, cheater, 0))), alone, "round {round}");
    }
}

#[test]
fn tasks_need_their_form_an_approval_and_a_stored_share() {
    let mut group = Group::replayable(3, 4, "tasks");
    let (_, task) = Session::key_generation(&group.committee).unwrap();
    let refusal = |started: Result<_, Error>| started.err();
    let signer = &mut group.nodes[0].signer;
    assert_eq!(refusal(signer.start(&task)), Some(Error::TaskRefused(Refusal::NotApproved)));
    signer.approve_key_generation(&group.committee.hash(), &group.committee.title()).unwrap();
    for length in 0..task.as_bytes().len() {
        let cut = Task::received(task.as_bytes()[..length].to_vec());
        assert_eq!(refusal(signer.start(&cut)), Some(Error::TaskRefused(Refusal::Form)));
    }
    assert_eq!(refusal(signer.start(&task)), None);
    let (_, key, _) = keyed(3, 4, "another committee");
    let (_, batch) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    assert_eq!(refusal(signer.start(&batch)), Some(Error::TaskRefused(Refusal::NoKeyShare)));
}

#[test]
fn committees_and_key_files_are_read_strictly() {
    let (group, key, _) = keyed(3, 4, "files");
    let bytes = group.committee.as_bytes();
    assert!(Committee::from_bytes(bytes).is_ok() && Committee::from_bytes(&bytes[1..]).is_err());
    let keys: Vec<_> = group.committee.keys().collect();
    let title = group.committee.title();
    let committee = |t, keys: &[HostKey]| Committee::new(t, 32, keys, &[1; 32], &title).err();
    assert_eq!(committee(3, &keys), None);
    assert_eq!(committee(2, &keys), Some(Error::BadCommittee));
    assert_eq!(committee(5, &keys), Some(Error::BadCommittee));
    assert_eq!(committee(3, &[&keys[..3], &keys[..1]].concat()), Some(Error::BadCommittee));
    let joined = HostKey::received([keys[0].as_bytes(), keys[1].as_bytes()].concat());
    let shifted = [joined, keys[2].clone(), keys[3].clone(), HostKey::received(vec![])];
    assert_eq!(committee(3, &shifted), Some(Error::BadCommittee));
    let mut bad = keys.clone();
    bad[2] = HostKey::received([&[0xff; 3][..], &keys[2].as_bytes()[3..]].concat());
    assert_eq!(committee(3, &bad), Some(Error::BadKemInput));
    for (zeros, due) in [(0, Some(Error::BadKemInput)), (1488, Some(Error::BadKemInput)), (1536, None)] {
        bad[2] = HostKey::received([&keys[2].as_bytes()[..zeros], &[0; 1568][zeros..]].concat());
        assert_eq!(committee(3, &bad), due, "a key with zeros from byte {zeros} on");
        let listed = [&bytes[..3], bad[2].as_bytes(), &bytes[3 + 1568..]].concat();
        assert_eq!(Committee::from_bytes(&listed).err(), due);
    }
    let mut stored = key.to_stored();
    assert_eq!(GroupKey::from_stored(&stored).unwrap().public_key(), key.public_key());
    let at = stored.len() - 1000;
    stored[at] ^= 1;
    assert_eq!(GroupKey::from_stored(&stored).err(), Some(Error::CertificateFalse));
    assert!(Message::new(&[0; 255], b"").is_ok());
    assert_eq!(Message::new(&[0; 256], b"").err(), Some(Error::ContextTooLong));
}

#[test]
fn a_process_whose_source_fails_sends_nothing_more() {
    let mut group = Group::replayable(3, 4, "source");
    let (broken, mut bytes) = (Arc::new(AtomicBool::new(false)), support::fixed("source".into()));
    let (seen, disk) = (broken.clone(), group.disks[0].clone());
    let source = move |out: &mut [u8]| {
        bytes(out);
        if seen.load(Relaxed) { Err(()) } else { Ok(()) }
    };
    group.nodes[0].signer = Signer::new(&group.seeds[0], &group.committee, disk, source, 0);
    let (mut session, task) = Session::key_generation(&group.committee).unwrap();
    let (mut runs, mut replies) = (Vec::new(), None);
    for (i, node) in (1..).zip(&mut group.nodes) {
        let (hash, title) = (group.committee.hash(), group.committee.title());
        (0..3).for_each(|_| node.signer.approve_key_generation(&hash, &title).unwrap());
        let (run, message) = node.signer.start(&task).unwrap();
        runs.push(run);
        replies = session.take(i, &message).unwrap();
    }
    broken.store(true, Relaxed);
    assert_eq!(group.nodes[0].signer.start(&task).err(), Some(Error::SourceFailed));
    // The source is sound again, yet the process starts no run and does not answer the reply to its live run.
    broken.store(false, Relaxed);
    assert_eq!(group.nodes[0].signer.start(&task).err(), Some(Error::SourceFailed));
    for (i, reply) in replies.unwrap() {
        let next = group.nodes[i as usize - 1].signer.step(runs[i as usize - 1], reply);
        assert_eq!(next.err(), (i == 1).then_some(Error::SourceFailed));
    }
    assert!(HostSeed::generate(|out: &mut [u8]| out.fill(1)).is_ok());
    assert_eq!(HostSeed::generate(|out: &mut [u8]| out.fill(0)).err(), Some(Error::SourceFailed));
}

#[test]
fn the_first_count_parts_two_starts_on_a_source_that_sticks() {
    let group = Group::replayable(3, 4, "stuck");
    let (_, task) = Session::key_generation(&group.committee).unwrap();
    let first = |count| {
        let (disk, stuck) = (group.disks[0].clone(), |out: &mut [u8]| out.fill(7));
        let mut signer = Signer::new(&group.seeds[0], &group.committee, disk, stuck, count);
        signer.approve_key_generation(&group.committee.hash(), &group.committee.title()).unwrap();
        signer.start(&task).unwrap().1
    };
    let (message, later) = (first(5), first(1 << 40));
    assert_eq!(message, first(5));
    assert!(message.chunks(32).zip(later.chunks(32)).all(|(one, other)| one != other));
}

#[test]
fn the_count_rises_between_two_batches_on_a_source_that_sticks() {
    let (group, key, _) = keyed(3, 4, "rising");
    let (disk, stuck) = (group.disks[0].clone(), |out: &mut [u8]| out.fill(7));
    let mut signer = Signer::new(&group.seeds[0], &group.committee, disk, stuck, 0);
    let (_, batch) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    let (first, second) = (signer.start(&batch).unwrap().1, signer.start(&batch).unwrap().1);
    assert!(first.chunks(32).zip(second.chunks(32)).all(|(one, other)| one != other));
}

#[test]
fn a_party_refuses_sets_and_lists_that_do_not_rise() {
    let (mut group, key, mut meter) = keyed(3, 5, "rising");
    let (_, task) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    for (set, due) in [([3, 1, 2, 3], true), ([3, 1, 1, 2], false), ([3, 1, 3, 2], false)] {
        let mut changed = parts(task.as_bytes());
        changed[4] = &set;
        assert_eq!(group.nodes[0].signer.start(&Task::received(encode(&changed))).is_ok(), due);
    }
    let mut batch = group.preprocess(&mut meter, &key, &[1, 2, 3], 8, None, &mut Honest).unwrap();
    let message = approved(&mut group, &key, b"m");
    let (_, opening) = batch.signing::<Vec<Signature>>(2, &message).unwrap();
    let &[_, a, b] = parts(opening.as_bytes())[1] else { panic!("two attempts") };
    for (node, list) in group.nodes.iter_mut().zip([[2, a, b], [2, a, a], [2, b, a]]) {
        let mut changed = parts(opening.as_bytes());
        changed[1] = &list;
        let opened = node.signer.open_signing(node.batch.unwrap(), &Opening::received(encode(&changed)));
        assert_eq!(opened.is_ok(), list[1] < list[2]);
    }
}
