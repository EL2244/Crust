//! A signer of the masked form and of the form with accept bits first refuses a request that does not fit its state,
//! and each refusal stands beside a twin that passes.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Abort, Committed, Group, Revealed, Session, Signer, Suite};

/// Bytes of a masked response at ML-DSA-65.
const RESPONSE: usize = 736 * 5;

/// A key of 2 of 3 and its parties.
fn key(suite: Suite, bound: bool) -> (Group, Vec<common::Party>) {
    let seeds = Seeds::Fixed("refusals");
    let (data, parties) = common::keygen(&mut Meter::new(3), suite, bound, 2, 3, seeds).unwrap();
    (rime::group(&parties[0].description, &data).unwrap(), parties)
}

/// Parties 1 and 2 after Commit in session n, the coordinator's session and its Reveal requests.
fn committed(g: &Group, p: [&Signer; 2], n: u8) -> (Session, [Committed; 2], Vec<Vec<u8>>) {
    let (o1, h1) = p[0].offer(&[n; 48]);
    let (o2, h2) = p[1].offer(&[n + 100; 48]);
    let (mut s, requests) = Session::begin(g, 0b011, &[h1, h2], &[[n; 32], [n + 1; 32]]).unwrap();
    let (c1, _, v1) = p[0].commit(o1, &requests[0], &[n + 1; 48]).unwrap();
    let (c2, _, v2) = p[1].commit(o2, &requests[1], &[n + 2; 48]).unwrap();
    s.committed(g, &[v1, v2]).unwrap();
    let reveals = s.reveal(b"", b"refusals").unwrap();
    (s, [c1, c2], reveals)
}

/// Parties 1 and 2 after Reveal, and the coordinator's Sign requests.
fn revealed(g: &Group, p: [&Signer; 2], n: u8) -> (Session, [Revealed; 2], Vec<Vec<u8>>) {
    let (mut s, [c1, c2], reveals) = committed(g, p, n);
    let (r1, x1) = p[0]
        .reveal(p[0].read_reveal(c1, &reveals[0]).unwrap(), p[0].group().gid(), 0b011, b"", b"refusals")
        .unwrap();
    let (r2, x2) = p[1]
        .reveal(p[1].read_reveal(c2, &reveals[1]).unwrap(), p[1].group().gid(), 0b011, b"", b"refusals")
        .unwrap();
    let signs = s.revealed(g, &[x1, x2]).unwrap();
    (s, [r1, r2], signs)
}

fn signers(parties: &[common::Party]) -> [&Signer; 2] {
    [parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap()]
}

/// Party 1's answer to its Reveal request after an edit.
fn reveal_with(suite: Suite, edit: impl Fn(&mut Vec<u8>)) -> Result<(), Abort> {
    let (g, parties) = key(suite, false);
    let p = signers(&parties);
    let (_, [c1, _], mut reveals) = committed(&g, p, 1);
    edit(&mut reveals[0]);
    p[0].read_reveal(c1, &reveals[0]).map(|_| ())
}

#[test]
fn reveal_refuses_a_wrong_request_in_both_forms() {
    for suite in [Suite::Masked65, Suite::Flags65] {
        assert_eq!(reveal_with(suite, |_| ()), Ok(()));
        // A signer set without party 1, and a set of three.
        assert_eq!(
            reveal_with(suite, |r| r[64..66].copy_from_slice(&0b110u16.to_le_bytes())),
            Err(Abort::Malformed)
        );
        assert_eq!(
            reveal_with(suite, |r| r[64..66].copy_from_slice(&0b111u16.to_le_bytes())),
            Err(Abort::Malformed)
        );
        // Another handle, and party 1's own commitment changed.
        assert_eq!(reveal_with(suite, |r| r[0] ^= 1), Err(Abort::Refused));
        assert_eq!(reveal_with(suite, |r| r[66 + 5] ^= 1), Err(Abort::Coordinator));
        // The other commitment changed is no fault of this request; Sign finds it.
        assert_eq!(reveal_with(suite, |r| r[66 + 64 + 5] ^= 1), Ok(()));
    }
}

/// Party 1's answer to its Sign request after an edit, in the masked form.
fn sign_with(edit: impl Fn(&mut Vec<u8>)) -> Result<(), Abort> {
    let (g, parties) = key(Suite::Masked65, false);
    let p = signers(&parties);
    let (_, [r1, _], mut signs) = revealed(&g, p, 2);
    edit(&mut signs[0]);
    p[0].sign(r1, &signs[0]).map(|_| ())
}

#[test]
fn sign_refuses_a_wrong_request() {
    assert_eq!(sign_with(|_| ()), Ok(()));
    assert_eq!(sign_with(|r| r[0] ^= 1), Err(Abort::Refused));
    // Party 1's own seed of the pad, then party 2's.
    assert_eq!(sign_with(|r| r[64 + 3] ^= 1), Err(Abort::Coordinator));
    assert_eq!(sign_with(|r| r[64 + 48 + 3] ^= 1), Err(Abort::Coordinator));
    assert_eq!(sign_with(|r| r.truncate(100)), Err(Abort::Malformed));
}

#[test]
fn a_flags_key_does_not_sign_in_the_masked_form() {
    let (g, parties) = key(Suite::Flags65, false);
    let p = signers(&parties);
    let (_, [r1, _], signs) = revealed(&g, p, 3);
    assert_eq!(p[0].sign(r1, &signs[0]).err(), Some(Abort::Refused));
    let (_, [r1, _], signs) = revealed(&g, p, 3);
    assert!(p[0].flag(r1, &signs[0]).is_ok());
}

#[test]
fn a_masked_key_sends_no_bits_ahead_and_respond_needs_its_handle() {
    let (g, parties) = key(Suite::Masked65, false);
    let p = signers(&parties);
    let (_, [r1, _], signs) = revealed(&g, p, 3);
    assert_eq!(p[0].flag(r1, &signs[0]).err(), Some(Abort::Refused));
    let (g, parties) = key(Suite::Flags65, false);
    let p = signers(&parties);
    for (handle, fine) in [(0, true), (1, false)] {
        let (_, [r1, _], signs) = revealed(&g, p, 3);
        let flagged = p[0].flag(r1, &signs[0]).unwrap().0;
        assert_eq!(p[0].respond_to(flagged, &[&signs[handle][..64], &[1]].concat()).is_ok(), fine);
    }
}

#[test]
fn the_coordinator_names_bits_of_a_wrong_length_and_a_last_response_above_q() {
    let (g, parties) = key(Suite::Flags65, false);
    let (mut s, _, _) = revealed(&g, signers(&parties), 3);
    assert_eq!(s.flagged(&g, &[vec![0], vec![0, 0]]), Err(Abort::Party(2)));
    assert_eq!(s.flagged(&g, &[vec![0], vec![0]]), Ok(None));
    let (g, parties) = key(Suite::Masked65, false);
    let (mut s, _, _) = revealed(&g, signers(&parties), 3);
    // Party 2 lists the last of 14 attempts alone.
    let value = |fill| [vec![0, 32], vec![fill; RESPONSE]].concat();
    assert_eq!(s.signed(&g, &[vec![0, 0], value(255)]), Err(Abort::Party(2)));
    assert_eq!(s.signed(&g, &[vec![0, 0], value(0)]), Ok(None));
}

/// Party 1's answer to Respond on a list of wanted attempts, and the accept bits that it gave.
fn respond_with(want: impl Fn(&[u8]) -> Vec<u8>) -> (Result<Vec<u8>, Abort>, Vec<u8>) {
    let (g, parties) = key(Suite::Flags65, false);
    let p = signers(&parties);
    let (_, [r1, _], signs) = revealed(&g, p, 4);
    let (f1, bits) = p[0].flag(r1, &signs[0]).unwrap();
    let flags: Vec<u8> = (0..6).map(|k| (bits[0] >> k) & 1).collect();
    let mut request = signs[0][..64].to_vec();
    let list = want(&flags);
    request.push(list.iter().enumerate().map(|(k, &b)| b << k).sum());
    (p[0].respond_to(f1, &request), flags)
}

#[test]
fn respond_counts_wanted_attempts_and_answers_only_accepted_ones() {
    // Four wanted attempts pass, five are refused whatever the accept bits.
    let (four, _) = respond_with(|_| vec![1, 1, 1, 1, 0, 0]);
    assert!(four.is_ok());
    assert_eq!(respond_with(|_| vec![1, 1, 1, 1, 1, 0]).0.err(), Some(Abort::Refused));
    // A wanted attempt that this party rejected brings no bytes.
    let (all, flags) = respond_with(|_| vec![1, 1, 1, 1, 0, 0]);
    let accepted = flags[..4].iter().filter(|&&b| b == 1).count();
    assert_eq!(all.unwrap().len(), RESPONSE * accepted);
    assert!(accepted < 4, "the twin needs an attempt that party 1 rejected; change the seeds if this fails");
}

/// Party 1's answers in a bound session, with its Commit request or its Reveal request edited.
fn bound_with(commit: impl Fn(&mut Vec<u8>), reveal: impl Fn(&mut Vec<u8>)) -> Result<(), Abort> {
    let (g, parties) = key(Suite::Masked65, true);
    let p = signers(&parties);
    let (o1, h1) = p[0].offer(&[5; 48]);
    let (o2, h2) = p[1].offer(&[6; 48]);
    let (mut s, mut requests) = Session::begin(&g, 0b011, &[h1, h2], &[[5; 32], [6; 32]]).unwrap();
    commit(&mut requests[0]);
    let (c1, _, v1) = p[0].commit(o1, &requests[0], &[7; 48])?;
    let (_, _, v2) = p[1].commit(o2, &requests[1], &[8; 48]).unwrap();
    s.committed(&g, &[v1, v2]).unwrap();
    let mut reveals = s.reveal(b"", b"bound").unwrap();
    reveal(&mut reveals[0]);
    p[0].read_reveal(c1, &reveals[0]).map(|_| ())
}

#[test]
fn a_bound_signer_refuses_a_foreign_handle_and_another_set() {
    assert_eq!(bound_with(|_| (), |_| ()), Ok(()));
    // The list names another handle at party 1's place.
    assert_eq!(bound_with(|r| r[98 + 5] ^= 1, |_| ()), Err(Abort::Refused));
    // Reveal names parties 1 and 3, which differ from the set of Commit.
    assert_eq!(
        bound_with(|_| (), |r| r[64..66].copy_from_slice(&0b101u16.to_le_bytes())),
        Err(Abort::Refused)
    );
}

#[test]
fn commit_refuses_another_handle_or_length() {
    let (g, parties) = key(Suite::Masked65, false);
    let p = signers(&parties);
    let attempt = |edit: &dyn Fn(&mut Vec<u8>)| {
        let (o1, h1) = p[0].offer(&[9; 48]);
        let h2 = p[1].offer(&[10; 48]).1;
        let mut requests = Session::begin(&g, 0b011, &[h1, h2], &[[9; 32], [10; 32]]).unwrap().1;
        edit(&mut requests[0]);
        p[0].commit(o1, &requests[0], &[11; 48]).map(|_| ())
    };
    assert_eq!(attempt(&|_| ()), Ok(()));
    assert_eq!(attempt(&|r| r[1] ^= 1), Err(Abort::Refused));
    assert_eq!(attempt(&|r| r.truncate(95)), Err(Abort::Malformed));
}
