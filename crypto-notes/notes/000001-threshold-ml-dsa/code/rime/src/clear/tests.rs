//! Signers that deviate or fault, the disputes that follow, and the refusals of each step beside a twin that passes.
use super::*;
use crate::KeyGen;
use crate::Next;
use crate::Relay;
use crate::Suite;
use crate::Verdict;
use crate::arith::zeros;
use crate::clear_judge::ClearSession;
use crate::clear_judge::Judged;
use crate::dispute::Attested;
use crate::dispute::Dispute;
use core::sync::atomic::AtomicU8;
use core::sync::atomic::Ordering;

/// How a signer deviates: a change of its pair seeds, a fixed false claim, or a fault in one computation of a claim,
/// in the cell that one such computation gives, or in the partner that Attest keeps or Accuse reads last.
#[derive(Default)]
pub(crate) struct Cheat {
    skew: u8,
    lie: u8,
    fault_at: u8,
    cell_at: u8,
    pub(crate) partner: Party,
    pub(crate) accused: Party,
    calls: AtomicU8,
}
impl Cheat {
    pub(crate) fn skew(&self, seeds: &mut [u8]) {
        seeds.iter_mut().step_by(48).for_each(|b| *b ^= self.skew);
    }
    pub(crate) fn claim(&self, mut a: Digest) -> Digest {
        let call = self.calls.fetch_add(1, Ordering::Relaxed) + 1;
        a[0] ^= u8::from(call == self.fault_at);
        if self.lie == 0 { a } else { [self.lie; 64] }
    }
    pub(crate) fn cell(&self) -> u32 {
        u32::from(self.calls.load(Ordering::Relaxed) == self.cell_at)
    }
}

struct Run {
    c: ClearGroup,
    xs: Vec<ClearSigner>,
    set: Parties,
}
/// A key of t of n, whose first t parties sign.
fn key(suite: Suite, t: u8, n: u8) -> Run {
    let seeds: Vec<Key> = (1..=n).map(|i| [i; 32]).collect();
    let keys: Vec<_> = seeds.iter().map(|s| crate::identity_key(s).unwrap()).collect();
    let d = crate::describe(suite, false, t, b"test", &keys);
    let mut relay = Relay::new(&d).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) =
        seeds.iter().map(|s| KeyGen::start(s, &d, &[9; 32]).unwrap()).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&messages).unwrap();
        messages.clear();
        for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply).unwrap() {
                Next::Round(run, message) => (runs.push(*run), messages.push(message)).0,
                Next::Certified(message) => messages.push(message),
            }
        }
    }
    let data = relay.finish(&messages).unwrap();
    let xs = seeds[..t.into()].iter().map(|s| ClearSigner::recover(s, &d, &data).unwrap()).collect();
    Run { c: ClearGroup::new(&d, &data).unwrap(), xs, set: (1 << t) - 1 }
}
fn small() -> Run {
    key(Suite::Clear65, 2, 3)
}

type Values = Vec<Vec<u8>>;
fn passed<T>(x: Result<Judged<T>, Abort>) -> T {
    let Ok(Judged::Passed(x)) = x else { panic!("the call did not pass") };
    x
}
fn disputed<T>(x: Result<Judged<T>, Abort>) -> Dispute {
    let Ok(Judged::Disputed(d)) = x else { panic!("no dispute") };
    *d
}
fn guilty(convicted: Parties, suspects: Parties) -> Verdict {
    Verdict { convicted, suspects }
}

impl Run {
    /// Session number n up to its Commit requests.
    fn begun(&self, mode: u8, n: u8) -> (ClearSession, Vec<ClearOffer>, Values) {
        let (offers, handles): (Vec<_>, Values) =
            self.xs.iter().map(|x| x.offer(&[mode], &[n; 48]).unwrap()).unzip();
        let salts = vec![[n; 32]; self.xs.len()];
        let (co, requests) = ClearSession::begin(&self.c, mode, self.set, &handles, &salts, mode).unwrap();
        (co, offers, requests)
    }
    /// Up to the Commit values.
    fn committed(&self, mode: u8, n: u8) -> (ClearSession, Vec<ClearCommitted>, Values) {
        let (co, offers, requests) = self.begun(mode, n);
        let each =
            self.xs.iter().zip(offers).zip(&requests).map(|((x, o), b)| x.commit(o, b, &[!n; 48]).unwrap());
        let (states, values) = each.map(|(c, _, value)| (c, value)).unzip();
        (co, states, values)
    }
    fn reveal(&self, states: Vec<ClearCommitted>, requests: &Values) -> (Vec<ClearRevealed>, Values) {
        let each = self.xs.iter().zip(states).zip(requests);
        each.map(|((x, c), b)| {
            x.reveal(x.read_reveal(c, b).unwrap(), x.group().gid(), self.set, b"", b"m").unwrap()
        })
        .unzip()
    }
    /// Up to the Reveal values, on the audits aud.
    fn revealed(&self, mode: u8, n: u8, aud: u8) -> (ClearSession, Vec<ClearRevealed>, Values) {
        let (mut co, states, values) = self.committed(mode, n);
        co.committed(&self.c, &values).unwrap();
        let requests = co.reveal(&self.c, b"", b"m", &[aud; 32]).unwrap();
        let (states, values) = self.reveal(states, &requests);
        (co, states, values)
    }
    fn sign(&self, states: Vec<ClearRevealed>, requests: &Values) -> (Vec<ClearRecord>, Values) {
        let each = self.xs.iter().zip(states).zip(requests).map(|((x, r), b)| x.sign(r, b));
        each.map(|(record, value)| (record, value.unwrap())).unzip()
    }
    /// Up to the Sign values.
    fn signed(&self, mode: u8, n: u8) -> (ClearSession, Vec<ClearRecord>, Values) {
        let (mut co, states, values) = self.revealed(mode, n, n);
        let (records, values) = self.sign(states, &passed(co.revealed(&self.c, &values)));
        (co, records, values)
    }
    /// Attest, and Accuse if the claims differ, for the parties 1 and 2. A party whose call fails is silent.
    fn settle(&self, d: Dispute, records: Vec<ClearRecord>) -> Verdict {
        let (pair, requests) = (d.pair().map(|i| usize::from(i) - 1), d.requests());
        let mut records: Vec<_> = records.into_iter().map(Some).collect();
        let replies =
            [0, 1].map(|e| self.xs[pair[e]].attest(records[pair[e]].take().unwrap(), &requests[e], &[7; 32]));
        let said = [0, 1].map(|e| replies[e].as_ref().ok().map(|x| x.1.clone()));
        let accusal = match d.attested(&self.c, said) {
            Attested::Verdict(v) => return v,
            Attested::Accuse(x) => x,
        };
        let (requests, mut kept) = (accusal.requests(), replies.map(|x| x.ok()));
        let keys = [0, 1].map(|e| self.xs[pair[e]].accuse(kept[e].take().unwrap().0, &requests[e]).ok());
        accusal.accused(&self.c, keys)
    }
}
fn close(states: Vec<ClearRevealed>) -> Vec<ClearRecord> {
    states.into_iter().map(ClearRevealed::close).collect()
}
/// The Attest request to the party of a record.
fn about(r: &ClearRecord, l: Party, x: u8) -> Vec<u8> {
    [&r.hd[..], &l.to_le_bytes(), &[x]].concat()
}

#[test]
fn a_wrong_residue_is_convicted() {
    // Party 2 sends other pair seeds, and then claims the true hash or a false one.
    for lie in [0, 7] {
        let mut run = small();
        (run.xs[1].cheat.skew, run.xs[1].cheat.lie) = (1, lie);
        let (mut co, states, values) = run.revealed(0, 1, 1);
        let d = disputed(co.revealed(&run.c, &values));
        assert_eq!(co.signed(&run.c, &values).err(), Some(Abort::Refused));
        assert_eq!(run.settle(d, close(states)), guilty(2, 0));
    }
}

#[test]
fn the_first_dispute_is_that_of_the_least_pair() {
    let mut run = key(Suite::Clear65, 3, 4);
    run.xs[2].cheat.skew = 1;
    let (mut co, _, values) = run.revealed(1, 1, 1);
    let d = disputed(co.revealed(&run.c, &values));
    assert_eq!((d.pair(), d.x), ([1, 3], 0));
}

/// At 3 of 4, party 3 sends other pair seeds and signs a false claim. Party 1 opens the pair key, or falls silent.
#[test]
fn a_dispute_runs_inside_its_batch_on_framed_replies() {
    use crate::host::{Step, head};
    for opens in [true, false] {
        let Run { c, mut xs, set } = key(Suite::Clear65, 3, 4);
        (xs[2].cheat.skew, xs[2].cheat.lie) = (1, 7);
        let (xs, gid): (Vec<_>, _) = (xs.into_iter().map(crate::ClearSigner::around).collect(), c.g.gid);
        let mut co = crate::ClearCoordinator::new(&c, &[3, 2, 1, 4]).unwrap();
        let q = co.offer(&c, 0, &[[1; 32]; 3]).unwrap();
        let (offers, v): (Vec<_>, Values) = (0..3).map(|i| xs[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
        let q = co.begin(&c, &v, &[[2; 32]; 3], 0).unwrap();
        let made = xs.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit(o, b, &[2; 48]).unwrap());
        let (states, v): (Vec<_>, Values) = made.map(|r| (r.0, r.2)).unzip();
        co.committed(&c, &v).unwrap();
        let q = co.reveal(&c, b"", b"m", &[3; 32]).unwrap();
        let read = xs.iter().zip(states).zip(&q).map(|((x, s), b)| (x, x.read_reveal(s, b).unwrap()));
        let (states, v): (Vec<_>, Values) =
            read.map(|(x, r)| x.reveal(r, &gid, set, b"", b"m").unwrap()).unzip();
        let Ok(crate::Judged::Disputed(q)) = co.revealed(&c, &v) else { panic!("no dispute") };
        let mut records = close(states);
        let b = xs[2].attest(records.remove(2), &q[2], &[7; 32]).unwrap().1;
        let (kept, a) = xs[0].attest(records.remove(0), &q[0], &[7; 32]).unwrap();
        assert!(q[1].is_empty() && co.attested(&c, &[a.clone(), vec![0; 65], b.clone()]).is_err());
        let Ok(crate::Attested::Accuse(q)) = co.attested(&c, &[a, vec![], b]) else {
            panic!("the claims differ")
        };
        let key = xs[0].accuse(kept, &q[0]).unwrap();
        assert!(key[..64] == head(&gid, 1, Step::Accuse, &q[0]) && Step::Accuse as u16 == 8 && co.is_open());
        assert_eq!(co.attested(&c, &[vec![], vec![], vec![]]).err(), Some(Abort::Refused));
        let verdict = co.accused(&c, &[if opens { key } else { vec![] }, vec![], vec![]]).unwrap();
        let (due, order) = if opens { (guilty(4, 0), [2, 1, 4, 3]) } else { (guilty(0, 5), [2, 4, 3, 1]) };
        assert_eq!(
            (verdict, co.order(), co.suspects(), co.is_open()),
            (due, &order[..], due.suspects, false)
        );
    }
}

/// Under a verifier that accepts nothing, each batch of mode 1 still ends, after two calls of Respond at most.
#[test]
fn a_batch_ends_when_no_attempt_is_left() {
    let Run { mut c, xs, set } = key(Suite::Clear65, 3, 3);
    c.g.pk[40] ^= 1;
    let (xs, gid): (Vec<_>, _) = (xs.into_iter().map(crate::ClearSigner::around).collect(), c.g.gid);
    let mut co = crate::ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
    let calls = |n: u8| {
        co.forget(7);
        let q = co.offer(&c, 1, &[[n; 32]; 3]).unwrap();
        let (offers, v): (Vec<_>, Values) = (0..3).map(|i| xs[i].offer(&q[i], &[n; 48]).unwrap()).unzip();
        let q = co.begin(&c, &v, &[[n; 32]; 3], 1).unwrap();
        let made = xs.iter().zip(offers).zip(&q).map(|((x, o), b)| x.commit(o, b, &[!n; 48]).unwrap());
        let (states, v): (Vec<_>, Values) = made.map(|r| (r.0, r.2)).unzip();
        co.committed(&c, &v).unwrap();
        let q = co.reveal(&c, b"", b"m", &[n; 32]).unwrap();
        let read = xs.iter().zip(states).zip(&q).map(|((x, s), b)| (x, x.read_reveal(s, b).unwrap()));
        let (states, v): (Vec<_>, Values) =
            read.map(|(x, r)| x.reveal(r, &gid, set, b"", b"m").unwrap()).unzip();
        let Ok(crate::Judged::Passed(q)) = co.revealed(&c, &v) else { panic!("Reveal passes") };
        let signed = xs.iter().zip(states).zip(&q).map(|((x, r), b)| x.sign(r, b));
        let (mut records, v): (Vec<_>, Values) = signed.map(|r| (r.0, r.1.unwrap())).unzip();
        assert!(matches!(co.signed(&c, &v), Ok(crate::Judged::Passed(None))));
        let mut calls = 0;
        while let Some(q) = co.want() {
            let answers = xs.iter().zip(records).zip(&q).map(|((x, r), b)| x.respond(r, b));
            let v: Values;
            (records, v) = answers.map(|r| (r.0, r.1.unwrap())).unzip();
            assert_eq!(co.responded(&c, &v), Ok(None));
            calls += 1;
            assert_eq!(co.is_open(), calls == 1);
        }
        assert!(!co.is_open());
        calls
    };
    assert!((0..100).map(calls).any(|calls| calls == 2));
}

#[test]
fn a_party_with_a_faulty_pair_key_cannot_attest_and_is_a_suspect() {
    let mut run = small();
    run.xs[1].share.pairs[0].1.0[0] ^= 1;
    let (mut co, states, values) = run.revealed(0, 1, 1);
    let d = disputed(co.revealed(&run.c, &values));
    assert_eq!(run.settle(d, close(states)), guilty(0, 2));
}

#[test]
fn two_cheaters_cannot_stall() {
    let mut run = small();
    for i in [1, 2] {
        let cheat = &mut run.xs[usize::from(i) - 1].cheat;
        (cheat.skew, cheat.lie) = (i, i);
    }
    // Both send a false key, a string of another length, nothing, or one of them the true key.
    let key = run.xs[0].share.pair(2).to_vec();
    let replies = [
        ([Some(vec![5; 32]), Some(vec![6; 32])], guilty(3, 0)),
        ([Some(vec![5; 33]), None], guilty(1, 0)),
        ([None, None], guilty(0, 3)),
        ([Some(vec![]), None], guilty(0, 3)),
        ([None, Some(key)], guilty(3, 0)),
    ];
    for (keys, verdict) in replies {
        let (mut co, states, values) = run.revealed(0, 1, 1);
        let d = disputed(co.revealed(&run.c, &values));
        let mut each = run.xs.iter().zip(close(states)).zip(d.requests());
        let said = [0, 1].map(|_| each.next().map(|((x, r), b)| x.attest(r, &b, &[7; 32]).unwrap().1));
        let Attested::Accuse(accusal) = d.attested(&run.c, said) else { panic!("the claims differ") };
        assert_eq!(accusal.accused(&run.c, keys), verdict);
    }
}

#[test]
fn a_claim_without_its_signature_convicts() {
    let mut run = small();
    run.xs[1].cheat.skew = 1;
    for cut in [false, true] {
        let (mut co, states, values) = run.revealed(0, 1, 1);
        let d = disputed(co.revealed(&run.c, &values));
        let mut records = close(states);
        let other = run.xs[1].attest(records.remove(1), &d.requests()[1], &[7; 32]).unwrap().1;
        let mut said = run.xs[0].attest(records.remove(0), &d.requests()[0], &[7; 32]).unwrap().1;
        if cut {
            said.truncate(64)
        } else {
            said[0] ^= 1
        }
        let Attested::Verdict(v) = d.attested(&run.c, [Some(said), (!cut).then_some(other)]) else {
            panic!("a verdict")
        };
        assert_eq!(v, guilty(1, 0));
    }
}

#[test]
fn a_false_tag_or_a_false_complaint_is_convicted() {
    let run = small();
    let (mut co, states, mut values) = run.revealed(0, 2, 2);
    *values[1].last_mut().unwrap() ^= 1;
    let (records, values) = run.sign(states, &passed(co.revealed(&run.c, &values)));
    assert_eq!(values[0], [1, 2, 0]);
    assert_eq!(run.settle(disputed(co.signed(&run.c, &values)), records), guilty(2, 0));
    let (mut co, records, mut values) = run.signed(0, 3);
    values[1] = vec![1, 1, 0];
    assert_eq!(run.settle(disputed(co.signed(&run.c, &values)), records), guilty(2, 0));
    for reply in [vec![1, 3, 0], vec![1, 2, 0], vec![1, 0, 0], vec![1, 255, 255], vec![1, 1, 0, 0], vec![1]] {
        let (mut co, _, mut values) = run.signed(0, 3);
        values[1] = reply;
        assert_eq!(co.signed(&run.c, &values).err(), Some(Abort::Party(2)));
    }
}

#[test]
fn no_key_opens_between_honest_parties() {
    let run = small();
    let attested = |n: u8| {
        let mut records = close(run.revealed(0, n, n).1);
        let (two, one) = (records.remove(1), records.remove(0));
        let (hd, requests) = (one.hd, [about(&one, 2, 0), about(&two, 1, 0)]);
        let kept = run.xs[0].attest(one, &requests[0], &[1; 32]).unwrap().0;
        (hd, kept, run.xs[1].attest(two, &requests[1], &[2; 32]).unwrap().1)
    };
    // The true claim, a changed one, and one from another session.
    for case in 0..3 {
        let (hd, kept, mut said) = attested(5);
        said[0] ^= u8::from(case == 1);
        let said = if case == 2 { attested(6).2 } else { said };
        assert_eq!(run.xs[0].accuse(kept, &join(&hd, &said)).err(), Some(Abort::Refused));
    }
}

#[test]
fn one_fault_in_a_claim_opens_nothing() {
    for (at, attests) in [(0, true), (1, false), (2, false), (3, true), (4, true)] {
        let mut run = small();
        run.xs[0].cheat.fault_at = at;
        let mut records = close(run.revealed(0, 1, 1).1);
        let (two, one) = (records.remove(1), records.remove(0));
        let (hd, requests) = (one.hd, [about(&one, 2, 4), about(&two, 1, 4)]);
        let said = run.xs[1].attest(two, &requests[1], &[2; 32]).unwrap().1;
        match run.xs[0].attest(one, &requests[0], &[1; 32]) {
            Ok((kept, _)) => assert!(attests && run.xs[0].accuse(kept, &join(&hd, &said)).is_err()),
            Err(e) => assert!(!attests && e == Abort::Nobody),
        }
    }
}

#[test]
fn one_fault_in_the_cell_or_the_partner_of_attest_sends_nothing() {
    // The struck partner is party 3, with which party 1 shares a key too. The first case is the twin.
    for (cell_at, partner) in [(0, 0), (1, 0), (2, 0), (0, 1)] {
        for x in [0, 4] {
            let mut run = small();
            (run.xs[0].cheat.cell_at, run.xs[0].cheat.partner) = (cell_at, partner);
            let one = close(run.revealed(0, 1, 1).1).remove(0);
            let request = about(&one, 2, x);
            let end = run.xs[0].attest(one, &request, &[1; 32]).err();
            assert_eq!(
                end,
                ((cell_at, partner) != (0, 0)).then_some(Abort::Nobody),
                "{cell_at} {partner} {x}"
            );
        }
    }
}

#[test]
fn one_fault_in_the_partner_of_accuse_opens_no_other_key() {
    // Party 2 lies, and the fault turns its number into that of party 3 after both tests. The first case is the twin.
    for accused in [0, 1] {
        let mut run = small();
        (run.xs[0].cheat.accused, run.xs[1].cheat.lie) = (accused, 7);
        let mut records = close(run.revealed(0, 1, 1).1);
        let (two, one) = (records.remove(1), records.remove(0));
        let (hd, requests) = (one.hd, [about(&one, 2, 0), about(&two, 1, 0)]);
        let said = run.xs[1].attest(two, &requests[1], &[2; 32]).unwrap().1;
        let kept = run.xs[0].attest(one, &requests[0], &[1; 32]).unwrap().0;
        let wanted = if accused == 0 { Ok(run.xs[1].share.pair(1).to_vec()) } else { Err(Abort::Nobody) };
        assert!(run.xs[0].accuse(kept, &join(&hd, &said)) == wanted, "{accused}");
    }
}

#[test]
fn accuse_needs_its_handle_and_a_sound_key() {
    for case in 0..4 {
        let mut run = small();
        run.xs[1].cheat.lie = 7;
        let mut records = close(run.revealed(0, 1, 1).1);
        let (two, one) = (records.remove(1), records.remove(0));
        let (hd, requests) = (one.hd, [about(&one, 2, 0), about(&two, 1, 0)]);
        let said = run.xs[1].attest(two, &requests[1], &[2; 32]).unwrap().1;
        let (kept, mut request) =
            (run.xs[0].attest(one, &requests[0], &[1; 32]).unwrap().0, join(&hd, &said));
        request[0] ^= u8::from(case == 1);
        run.xs[0].share.pairs[0].1.0[0] ^= u8::from(case == 2);
        let ends = [None, Some(Abort::Refused), Some(Abort::Nobody), Some(Abort::Refused)];
        assert_eq!(run.xs[usize::from(case == 3)].accuse(kept, &request).err(), ends[case]);
    }
}

#[test]
fn attest_names_a_cell_of_a_co_signer() {
    let (halved, whole) = (small(), key(Suite::Clear65, 2, 2));
    let malformed = Some(Abort::Malformed);
    let cases = [
        (&halved, 2, 0, None),
        (&halved, 2, 5, None),
        (&halved, 2, 6, malformed),
        (&halved, 1, 0, malformed),
        (&halved, 3, 0, malformed),
        (&halved, 0, 0, malformed),
        (&whole, 2, 3, malformed),
        (&whole, 2, 4, None),
    ];
    for (run, l, x, end) in cases {
        let record = close(run.revealed(1, 1, 1).1).remove(0);
        let request = about(&record, l, x);
        assert_eq!(run.xs[0].attest(record, &request, &[1; 32]).err(), end);
    }
    // Another handle, and the record of another party.
    for by in [0, 1] {
        let record = close(halved.revealed(1, 1, 1).1).remove(0);
        let mut request = about(&record, 2 - by, 0);
        request[0] ^= 1 - by as u8;
        assert_eq!(halved.xs[usize::from(by)].attest(record, &request, &[1; 32]).err(), Some(Abort::Refused));
    }
}

#[test]
fn the_record_outlives_a_failed_step() {
    let run = small();
    let (record, reply) = run.xs[0].sign(run.revealed(1, 1, 1).1.remove(0), &[0; 3]);
    assert_eq!(reply.err(), Some(Abort::Malformed));
    let (record, reply) = run.xs[0].respond(record, &[0; 65]);
    assert_eq!(reply.err(), Some(Abort::Refused));
    let request = about(&record, 2, 0);
    assert!(run.xs[0].attest(record, &request, &[1; 32]).is_ok());
}

#[test]
fn split_audits_give_no_response() {
    let run = small();
    let ((_, mut states, own), (_, _, other)) = (run.revealed(0, 7, 7), run.revealed(0, 7, 9));
    let request =
        [&states[0].c.hd[..], &own[0][..48], &other[1][..48], &other[1][other[1].len() - 32..]].concat();
    assert_eq!(run.xs[0].sign(states.remove(0), &request).1.unwrap(), [1, 2, 0]);
}

#[test]
fn a_signer_refuses_a_wrong_request() {
    let run = small();
    let (refused, malformed) = (Some(Abort::Refused), Some(Abort::Malformed));
    assert_eq!([&[][..], &[2], &[0, 0]].map(|b| run.xs[0].offer(b, &[1; 48]).err()), [malformed; 3]);
    // Commit: the handle, the set, the own handle in hds and the modes.
    for (at, x, end) in [
        (0, 0, None),
        (0, 1, refused),
        (96, 5, malformed),
        (98, 1, refused),
        (226, 2, refused),
        (226, 4, malformed),
    ] {
        let (_, mut offers, mut requests) = run.begun(0, 1);
        requests[0][at] ^= x;
        assert_eq!(run.xs[0].commit(offers.remove(0), &requests[0], &[2; 48]).err(), end);
    }
    let (_, mut offers, mut requests) = run.begun(0, 1);
    (requests[0][0], requests[0][98]) = (requests[0][0] ^ 1, requests[0][98] ^ 1);
    assert_eq!(run.xs[0].commit(offers.remove(0), &requests[0], &[2; 48]).err(), refused);
    // Reveal: the handle and the own digest.
    for (at, x, end) in [(0, 0, None), (0, 1, refused), (96, 1, Some(Abort::Coordinator))] {
        let (mut co, mut states, values) = run.committed(0, 1);
        co.committed(&run.c, &values).unwrap();
        let mut requests = co.reveal(&run.c, b"", b"m", &[1; 32]).unwrap();
        requests[0][at] ^= x;
        assert_eq!(run.xs[0].read_reveal(states.remove(0), &requests[0]).err(), end);
    }
    // Sign: the handle, the own seed and that of the co-signer.
    for (at, x, end) in
        [(0, 0, None), (0, 1, refused), (64, 1, Some(Abort::Coordinator)), (112, 1, Some(Abort::Coordinator))]
    {
        let (mut co, mut states, values) = run.revealed(0, 1, 1);
        let mut requests = passed(co.revealed(&run.c, &values));
        requests[0][at] ^= x;
        assert_eq!(run.xs[0].sign(states.remove(0), &requests[0]).1.err(), end);
    }
}

/// A record of party 1 with five responses that wait among six attempts.
fn waiting(run: &Run) -> ClearRecord {
    let mut record = close(run.revealed(1, 1, 1).1).remove(0);
    let responses = Wiped::new((0..60).collect());
    record.waiting = Some(Waiting { first: true, marks: vec![1, 1, 1, 1, 1, 0], responses });
    record
}

#[test]
fn respond_takes_four_at_first_then_the_others_and_no_attempt_twice() {
    let run = small();
    let call = |by: usize, r: ClearRecord, bits: u8| {
        let request = join(&r.hd, &[bits]);
        run.xs[by].respond(r, &request)
    };
    for (by, bits) in [(0, 31), (0, 32), (1, 1)] {
        let (record, reply) = call(by, waiting(&run), bits);
        assert_eq!((reply.err(), call(0, record, 1).1.err()), (Some(Abort::Refused), Some(Abort::Refused)));
    }
    let (record, reply) = call(0, waiting(&run), 5);
    assert_eq!(reply.unwrap(), (0..10).chain(20..30).collect::<Vec<u8>>());
    assert_eq!(call(0, record, 1).1.err(), Some(Abort::Refused));
    let (record, reply) = call(0, call(0, waiting(&run), 0).0, 31);
    assert_eq!(reply.unwrap().len(), 50);
    assert_eq!(call(0, record, 0).1.err(), Some(Abort::Refused));
    let record = waiting(&run);
    let request = join(&[0; 64], &[1]);
    assert_eq!(run.xs[0].respond(record, &request).1.err(), Some(Abort::Refused));
}

#[test]
fn a_rejected_response_never_waits() {
    let o = Outcomes { codes: Wiped::new(vec![0, 1, 2, 3]), responses: Wiped::new(vec![9; 8]) };
    let w = willing(o, 2);
    assert_eq!((&w.marks[..], &w.responses.0[..]), (&[0, 1, 0, 0][..], &[0, 0, 9, 9, 0, 0, 0, 0][..]));
}

#[test]
fn the_judge_convicts_a_false_commitment_or_opening() {
    let run = small();
    let (part, count) = (run.c.g.row.part_len(), drawn(&run.c.g.row, 0));
    // A list that does not give the handle.
    let (mut co, _, mut values) = run.committed(0, 1);
    values[1][64 + part * count] ^= 1;
    assert_eq!(co.committed(&run.c, &values).err(), Some(Abort::Party(2)));
    // Cells that the nonces do not give.
    let (mut co, states, mut values) = run.committed(0, 1);
    (0..count).for_each(|j| values[1][64 + part * j] ^= 1);
    co.committed(&run.c, &values).unwrap();
    let values = run.reveal(states, &co.reveal(&run.c, b"", b"m", &[1; 32]).unwrap()).1;
    assert_eq!(co.revealed(&run.c, &values).err(), Some(Abort::Party(2)));
    // The seed of the pad, a nonce seed and a pair seed of the last audit.
    for at in [0, 48, 48 + 96 * 3 + 48] {
        let (mut co, _, mut values) = run.revealed(0, 1, 1);
        values[0][at] ^= 1;
        assert_eq!(co.revealed(&run.c, &values).err(), Some(Abort::Party(1)));
    }
}

#[test]
fn the_judge_convicts_a_seed_that_was_not_listed() {
    // Party 2 lists other digests than those of the nonce seeds that it uses.
    let run = small();
    let (mut offers, mut handles): (Vec<_>, Values) =
        run.xs.iter().map(|x| x.offer(&[0], &[1; 48]).unwrap()).unzip();
    offers[1].list.0.iter_mut().step_by(128).for_each(|b| *b ^= 1);
    offers[1].hd = halves::handle(&run.c.g, 0, &offers[1].list.0);
    handles[1] = offers[1].hd.to_vec();
    let (mut co, requests) = ClearSession::begin(&run.c, 0, 3, &handles, &[[1; 32]; 2], 0).unwrap();
    let each = run.xs.iter().zip(offers).zip(&requests).map(|((x, o), b)| x.commit(o, b, &[2; 48]).unwrap());
    let (states, values): (Vec<_>, Values) = each.map(|(c, _, value)| (c, value)).unzip();
    co.committed(&run.c, &values).unwrap();
    let values = run.reveal(states, &co.reveal(&run.c, b"", b"m", &[1; 32]).unwrap()).1;
    assert_eq!(co.revealed(&run.c, &values).err(), Some(Abort::Party(2)));
}

#[test]
fn the_judge_convicts_a_false_outcome() {
    let run = small();
    let g = &run.c.g;
    // The Sign value of party 2 in mode 1 after a change of its outcomes, and the coin of each live attempt.
    let forged = |n: u8, change: &dyn Fn(&mut Vec<u8>, &[u64]) -> bool| {
        let (mut co, states, values) = run.revealed(1, n, n);
        let (r, requests) = (&states[1], passed(co.revealed(&run.c, &values)));
        let seeds: Values = r.live.iter().map(|&j| r.c.seeds.0[j][48..96].to_vec()).collect();
        let coin =
            |(&j, cs): (&usize, &Vec<u8>)| audit::coin(g, 2, j, &audit::coin_seed(g, 2, j, cs).0, &r.ssid);
        let coins: Vec<u64> = r.live.iter().zip(&seeds).map(coin).collect();
        let mut values = run.sign(states, &requests).1;
        let mut codes: Vec<u8> = (0..6).map(|m| values[1][1 + m / 4] >> (2 * (m % 4)) & 3).collect();
        let changed = change(&mut codes, &coins);
        let excuses = (0..6).filter(|&m| codes[m] == 2).flat_map(|m| seeds[m].clone());
        values[1] = [0].into_iter().chain(pack::put_codes(&codes, 2)).chain(excuses).collect();
        changed.then(|| co.signed(&run.c, &values).err())
    };
    let level = g.row.places[0].forcing;
    let excuse = |low: bool| {
        move |codes: &mut Vec<u8>, coins: &[u64]| {
            let at = (0..6).find(|&m| codes[m] == 1 && (coins[m] < level) == low);
            at.map(|m| codes[m] = 2).is_some()
        }
    };
    let first =
        |change: &dyn Fn(&mut Vec<u8>, &[u64]) -> bool| (1..40).find_map(|n| forged(n, change)).unwrap();
    assert_eq!(first(&excuse(false)), None);
    assert_eq!(first(&excuse(true)), Some(Abort::Party(2)));
    // No outcome where there is a pick.
    let none =
        |codes: &mut Vec<u8>, _: &[u64]| (0..6).find(|&m| codes[m] != 0).map(|m| codes[m] = 0).is_some();
    assert_eq!(first(&none), Some(Abort::Party(2)));
    // An excuse with a seed that was not listed, and another first byte.
    let n = (1..40).find(|&n| run.signed(1, n).2[1].len() > 3).unwrap();
    for (at, x) in (1..16).map(|x| (3, x)).chain([(0, 2)]) {
        let (mut co, _, mut values) = run.signed(1, n);
        values[1][at] ^= x;
        assert_eq!(co.signed(&run.c, &values).err(), Some(Abort::Party(2)));
    }
}

#[test]
fn the_judge_convicts_a_long_response() {
    let run = small();
    let n = (1..40).find(|&n| run.signed(0, n).2[1].len() > 3360).unwrap();
    for x in [0, 1] {
        let (mut co, _, mut values) = run.signed(0, n);
        *values[1].last_mut().unwrap() ^= x;
        assert_eq!(co.signed(&run.c, &values).err(), if x == 0 { None } else { Some(Abort::Party(2)) });
    }
}

#[test]
fn each_clause_of_short_binds() {
    let run = small();
    let (g, v) = (&run.c.g, run.c.g.row.places[0].v);
    // Under the challenge 1, the vector t = A z - gap - 2 Centre(0) gives the chosen gap for the cells 0.
    let short = |z: &[Poly], gap: &[Poly]| {
        let (mut c, mut t) = ([0; 256], zeros(6));
        c[0] = 1;
        crate::fips::mat_vec(&g.a, z, &mut t);
        add_times(-1, gap, &mut t);
        add_times(-1, &[[2 * (crate::fips::Q >> 11); 256]; 6], &mut t);
        halves::short(g, &c, z, &t, &zeros(6))
    };
    let root = |x: u64| crate::arith::isqrt(x) as i32;
    let one = |count: usize, x: i32| {
        let mut p = zeros(count);
        p[count - 1][255] = x;
        p
    };
    for sign in [1, -1] {
        for (more, holds) in [(0, 1), (1, 0)] {
            assert_eq!(short(&one(5, sign * (2 * root(1058 * v) + more)), &zeros(6)), holds);
            assert_eq!(short(&zeros(5), &one(6, sign * (2 * (root(529 * v / 16) + 4100) + more))), holds);
            let (z, gap) = (root(6 * 4 * 32 * v / 5) + more, root(6 * 4 * (v + 5_592_406) / 5) + more);
            assert_eq!(short(&[[sign * z; 256]; 5], &zeros(6)), holds);
            assert_eq!(short(&zeros(5), &[[sign * gap; 256]; 6]), holds);
        }
    }
}

#[test]
fn silent_signers_and_abstainers_are_suspects() {
    let run = small();
    let (mut co, _, mut values) = run.signed(1, 1);
    values[1] = vec![1, 1, 0];
    co.silent(2);
    assert_eq!((co.signed(&run.c, &values).err(), co.suspects()), (Some(Abort::Nobody), 2));
    // An empty value or handle counts as silence with no note.
    let (mut co, _, mut values) = run.signed(1, 1);
    values[1] = Vec::new();
    assert_eq!((co.signed(&run.c, &values).err(), co.suspects()), (Some(Abort::Nobody), 2));
    let empty = ClearSession::begin(&run.c, 0, 3, &[vec![1; 64], Vec::new()], &[[1; 32]; 2], 0);
    assert_eq!(empty.err(), Some(Abort::Nobody));
    // Party 2 abstains at each attempt with a pick.
    let (mut co, _, mut values) = run.signed(1, 1);
    let codes: Vec<u8> =
        (0..6).map(|m| 3 * u8::from(values[1][1 + m / 4] >> (2 * (m % 4)) & 3 != 0)).collect();
    values[1] = join(&[0], &pack::put_codes(&codes, 2));
    assert_eq!(passed(co.signed(&run.c, &values)), None);
    assert_eq!((co.want(), co.suspects()), (None, 2));
}

#[test]
fn the_coordinator_takes_its_steps_in_order() {
    let run = small();
    let refused = Some(Abort::Refused);
    let handles = [vec![1; 64], vec![2; 64]];
    let begin = |mode, s, next| ClearSession::begin(&run.c, mode, s, &handles, &[[1; 32]; 2], next).err();
    assert_eq!(
        [begin(1, 3, 1), begin(2, 3, 0), begin(0, 3, 2), begin(0, 9, 0)],
        [None, refused, refused, refused]
    );
    let short = ClearSession::begin(&run.c, 0, 3, &[vec![1; 64], vec![2; 63]], &[[1; 32]; 2], 0);
    assert_eq!(short.err(), Some(Abort::Party(2)));
    let (mut co, _, values) = run.committed(1, 1);
    assert_eq!(co.reveal(&run.c, b"", b"m", &[1; 32]).err(), refused);
    assert_eq!(co.revealed(&run.c, &values).err(), refused);
    assert_eq!(co.signed(&run.c, &values).err(), refused);
    assert_eq!((co.want(), co.responded(&run.c, &values).err()), (None, refused));
    assert_eq!(co.committed(&run.c, &values[..1]).err(), refused);
    co.committed(&run.c, &values).unwrap();
    assert_eq!(co.committed(&run.c, &values).err(), refused);
    assert_eq!(co.reveal(&run.c, &[0; 256], b"m", &[1; 32]).err(), refused);
}

#[test]
fn two_signers_need_one_round_trip() {
    let run = small();
    let session = |n: u8, host: usize, change: u8| {
        let (mut co, mut states, values) = run.committed(0, n);
        co.committed(&run.c, &values).unwrap();
        let (far, requests) = (1 - host, co.reveal(&run.c, b"", b"m", &[n; 32]).unwrap());
        let (remote, local) = (states.remove(far), states.remove(0));
        let q = run.xs[host].read_reveal(local, &requests[host]).unwrap();
        let (local, early) = run.xs[host].reveal(q, run.xs[host].group().gid(), 3, b"", b"m").unwrap();
        let mut request = co.pair_request(&run.c, host as u16 + 1, &requests[far], &early).unwrap();
        *request.last_mut().unwrap() ^= change;
        let (q, other) = run.xs[far].read_pair(remote, &request).unwrap();
        let (_, reply) =
            run.xs[far].reveal_and_sign(q, run.xs[far].group().gid(), 3, b"", b"m", &other).unwrap();
        let reply = reply.unwrap();
        let (second, third) = ClearSession::split_reply(&run.c, far as u16 + 1, &reply).unwrap();
        let order = |mine: Vec<u8>, theirs: Vec<u8>| if host == 0 { [mine, theirs] } else { [theirs, mine] };
        let requests = passed(co.revealed(&run.c, &order(early, second)));
        co.signed(&run.c, &order(run.xs[host].sign(local, &requests[host]).1.unwrap(), third))
    };
    for host in [0, 1] {
        let sig = (1..9).find_map(|n| passed(session(n, host, 0))).unwrap();
        assert!(harness::stock::verifies(run.c.g.public_key(), b"", b"m", &sig));
        // A changed tag draws a complaint about the host.
        assert_eq!(disputed(session(1, host, 1)).pair(), [1, 2]);
    }
    assert_eq!(ClearSession::split_reply(&run.c, 2, &[0; 463]).err(), Some(Abort::Party(2)));
    // The value of the local signer is judged first.
    let (mut co, _, mut values) = run.revealed(0, 1, 1);
    let mut early = |own, value: &[u8]| co.pair_request(&run.c, own, &[], value).err();
    assert_eq!([early(1, &values[0]), early(3, &values[0])], [None, Some(Abort::Refused)]);
    values[0][0] ^= 1;
    assert_eq!([early(1, &values[0]), early(2, &[0; 463])], [Some(Abort::Party(1)), Some(Abort::Party(2))]);
    assert_eq!(run.begun(0, 1).0.pair_request(&run.c, 1, &[], &[0; 464]).err(), Some(Abort::Refused));
    let (mut co, mut states, values) = run.committed(0, 1);
    co.committed(&run.c, &values).unwrap();
    let requests = co.reveal(&run.c, b"", b"m", &[1; 32]).unwrap();
    let q = run.xs[0].read_reveal(states.remove(0), &requests[0]).unwrap();
    assert_eq!(
        run.xs[0].reveal_and_sign(q, run.xs[0].group().gid(), 3, b"", b"m", &[0; 47]).err(),
        Some(Abort::Malformed)
    );
    assert_eq!(run.xs[1].read_pair(states.remove(0), &[0; 79]).err(), Some(Abort::Malformed));
    // Three signers have no such order.
    let three = key(Suite::Clear65, 3, 3);
    let (mut co, mut states, values) = three.committed(1, 1);
    co.committed(&three.c, &values).unwrap();
    let requests = co.reveal(&three.c, b"", b"m", &[1; 32]).unwrap();
    assert_eq!(co.pair_request(&three.c, 1, &[], &[0; 304]).err(), Some(Abort::Refused));
    let q = three.xs[0].read_reveal(states.remove(0), &requests[0]).unwrap();
    assert_eq!(
        three.xs[0].reveal_and_sign(q, three.xs[0].group().gid(), 7, b"", b"m", &[0; 80]).err(),
        Some(Abort::Malformed)
    );
}

#[test]
fn the_rule_splits_where_the_reference_splits() {
    // e, Q, the blur and the greatest private coin that responds under a forcing coin, from open_form.outcome.
    let row = crate::Row::find(Suite::Clear65, 2, 3).unwrap();
    let table = accept::exps(row.z(0));
    for (e, q, blur, v) in [
        (60000000000, 40000000, -300000000, 12641648804656327405),
        (45000000000, 90000001, 200000000, 14797272130844153008),
    ] {
        let rule = |v: u64| rule_halved(&row.places[0], row.z(0), &table, e, q, blur, 0, v);
        assert_eq!((rule(v), rule(v + 1)), (1, 3));
    }
}

#[test]
fn a_response_that_is_not_short_becomes_an_abstention() {
    let run = small();
    let n = (1..40).find(|&n| run.signed(0, n).2[0].len() > 3360).unwrap();
    let (mut co, mut states, values) = run.revealed(0, n, n);
    states[0].c.cells.0.iter_mut().for_each(|p| p[0] ^= 256);
    let values = run.sign(states, &passed(co.revealed(&run.c, &values))).1;
    assert!(values[0].len() < 3360);
    assert_eq!((passed(co.signed(&run.c, &values)), co.suspects()), (None, 1));
}

#[test]
fn attempts_without_a_pick_have_no_outcome() {
    // With a filter that no challenge passes, a signer and the coordinator end the session.
    let (mut run, mut strict) = (small(), small().c);
    strict.g.row.filter = -1;
    let (mut co, _, values) = run.revealed(1, 1, 1);
    assert_eq!(co.revealed(&strict, &values).err(), Some(Abort::Nobody));
    // With a filter that some challenges pass at the coordinator alone, the outcomes do not fit its picks.
    let misfit = (0..2048).step_by(16).find_map(|filter| {
        strict.g.row.filter = filter;
        let (mut co, states, values) = run.revealed(1, 1, 1);
        let Ok(Judged::Passed(requests)) = co.revealed(&strict, &values) else { return None };
        (co.attempts().0 < 6).then(|| co.signed(&strict, &run.sign(states, &requests).1).err())
    });
    assert_eq!(misfit, Some(Some(Abort::Party(1))));
    let (mut co, mut states, values) = run.revealed(1, 1, 1);
    let requests = passed(co.revealed(&run.c, &values));
    run.xs[0].c.g.row.filter = -1;
    assert_eq!(run.xs[0].sign(states.remove(0), &requests[0]).1.err(), Some(Abort::Nobody));
}

#[test]
fn the_judge_convicts_a_digest_that_the_seed_does_not_open() {
    let run = small();
    let (mut co, mut states, mut values) = run.committed(0, 1);
    (states[1].cm[0], values[1][0]) = (states[1].cm[0] ^ 1, values[1][0] ^ 1);
    co.committed(&run.c, &values).unwrap();
    let values = run.reveal(states, &co.reveal(&run.c, b"", b"m", &[1; 32]).unwrap()).1;
    assert_eq!(co.revealed(&run.c, &values).err(), Some(Abort::Party(2)));
    assert_eq!(co.revealed(&run.c, &[]).err(), Some(Abort::Refused));
}

#[test]
fn a_false_key_convicts_its_sender_alone() {
    let mut run = small();
    (run.xs[1].cheat.skew, run.xs[1].cheat.lie) = (1, 7);
    let (mut co, states, values) = run.revealed(0, 1, 1);
    let d = disputed(co.revealed(&run.c, &values));
    let mut each = run.xs.iter().zip(close(states)).zip(d.requests());
    let said = [0, 1].map(|_| each.next().map(|((x, r), b)| x.attest(r, &b, &[7; 32]).unwrap().1));
    let Attested::Accuse(accusal) = d.attested(&run.c, said) else { panic!("the claims differ") };
    assert_eq!(accusal.accused(&run.c, [None, Some(vec![5; 32])]), guilty(2, 0));
}

#[test]
fn each_response_of_a_signer_is_judged() {
    let (w, mut tried) = (small(), 0);
    let len = crate::halves::response_len(&w.c.group().row);
    for n in 0..8 {
        let (mut co, _, mut values) = w.signed(0, n);
        let sent = values[1].len() / len;
        if sent > 1 {
            let at = values[1].len() - sent * len;
            values[1][at..at + 64].fill(85);
            assert_eq!(co.signed(&w.c, &values).err(), Some(Abort::Party(2)));
            tried += 1;
        }
    }
    assert!(tried > 0);
}
