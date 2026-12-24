//! The forms with one round after the message: whole runs, the verifier, and runs in which a message is altered.
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use harness::{Hop, Meter, Phase, stock};
use rime::{Abort, Batch, Suite, verify_stamped};

type Signed = Result<(Vec<u8>, Vec<u8>), String>;

/// One signature on "message 0" by the listed parties, under a context.
fn run_as(suite: Suite, meter: &mut Meter, n: usize, signers: &[usize], ctx: &[u8]) -> Signed {
    let seeds = Seeds::Fixed("stamped");
    let (data, parties) = common::keygen(meter, suite, false, signers.len(), n, seeds)?;
    common::sign_once(meter, &data, &parties, signers, ctx, 1, seeds)
}
fn run(meter: &mut Meter, n: usize, signers: &[usize], ctx: &[u8]) -> Signed {
    run_as(Suite::Stamped87, meter, n, signers, ctx)
}

#[test]
fn one_round_follows_the_message() {
    for (n, signers) in [(3, &[0, 2][..]), (5, &[1, 3, 4][..])] {
        let mut meter = Meter::new(n);
        let (pk, sig) = run(&mut meter, n, signers, b"app").unwrap();
        assert_eq!((pk.len(), sig.len(), meter.of(Phase::Online).rounds), (2592, 4693, 1));
    }
}

#[test]
fn the_verifier_binds_stamp_context_and_message() {
    let (pk, sig) = run(&mut Meter::new(3), 3, &[0, 1], b"app").unwrap();
    assert!(verify_stamped(&pk, b"app", b"message 0", &sig));
    for at in [0, 63, 64, 65, 66, 4692] {
        let mut changed = sig.clone();
        changed[at] ^= 1;
        assert!(!verify_stamped(&pk, b"app", b"message 0", &changed));
    }
    assert!(!verify_stamped(&pk, b"apq", b"message 0", &sig));
    assert!(!verify_stamped(&pk, b"app", b"message 1", &sig));
    assert!(!verify_stamped(&pk, b"app", b"message 0", &sig[..4692]));
    assert!(!verify_stamped(&pk, b"app", b"message 0", &sig[..10]));
    stock::assert_refused(&pk, b"app", b"message 0", &sig[66..]);
}

#[test]
fn a_context_has_at_most_189_bytes() {
    let (pk, sig) = run(&mut Meter::new(3), 3, &[0, 1], &[7; 189]).unwrap();
    assert!(verify_stamped(&pk, &[7; 189], b"message 0", &sig));
    assert!(!verify_stamped(&pk, &[7; 190], b"message 0", &sig));
    assert_eq!(run(&mut Meter::new(3), 3, &[0, 1], &[7; 190]).unwrap_err(), "Refused");
}

/// A run of parties 1 and 2 in which the first message of this step, to or from party 2, is changed. The steps are
/// Commit (0) and Bind (1) before the message, and Sign (0) after it. It gives the rounds of signing too,
/// of which Offer is the first.
fn altered(phase: Phase, step: usize, from_party: bool, change: fn(&mut Vec<u8>)) -> (Signed, u64) {
    altered_as(Suite::Stamped87, phase, step, from_party, change)
}
fn altered_as(
    suite: Suite,
    phase: Phase,
    step: usize,
    from_party: bool,
    change: fn(&mut Vec<u8>),
) -> (Signed, u64) {
    let (mut meter, mut done) = (Meter::new(3), false);
    meter.tamper(move |hop, mut message| {
        let offer = (hop.phase, hop.step) == (Phase::Offline, 0) && message.len() <= 64;
        if hop == (Hop { phase, step, party: 1, from_party }) && !offer && !done {
            change(&mut message);
            done = true;
        }
        Some(message)
    });
    let signed = run_as(suite, &mut meter, 3, &[0, 1], b"app");
    (signed, meter.of(Phase::Offline).rounds + meter.of(Phase::Online).rounds)
}
/// The refusal, which must come in the round of the change.
fn refusal(phase: Phase, step: usize, from_party: bool, change: fn(&mut Vec<u8>)) -> String {
    let (signed, rounds) = altered(phase, step, from_party, change);
    assert_eq!(rounds, if phase == Phase::Online { 4 } else { 2 + step as u64 });
    signed.unwrap_err()
}

#[test]
fn an_unchanged_run_signs_in_its_first_session() {
    for (phase, step) in [(Phase::Offline, 0), (Phase::Offline, 1), (Phase::Online, 0)] {
        for from_party in [false, true] {
            let (signed, rounds) = altered(phase, step, from_party, |_| ());
            assert!(signed.is_ok() && rounds == 4);
        }
    }
}

#[test]
fn a_signer_refuses_a_wrong_request() {
    use Phase::{Offline, Online};
    // Commit: another handle, a set without the party, a set of three, a byte too many.
    assert_eq!(refusal(Offline, 0, false, |m| m[0] ^= 1), "Refused");
    assert_eq!(refusal(Offline, 0, false, |m| m[96] = 5), "Malformed");
    assert_eq!(refusal(Offline, 0, false, |m| m[96] = 7), "Malformed");
    assert_eq!(refusal(Offline, 0, false, |m| m.push(0)), "Malformed");
    // Bind: another handle, a list without the own digest, a short total.
    assert_eq!(refusal(Offline, 1, false, |m| m[0] ^= 1), "Refused");
    assert_eq!(refusal(Offline, 1, false, |m| m[128] ^= 1), "Coordinator");
    assert_eq!(refusal(Offline, 1, false, |m| m.truncate(1000)), "Malformed");
    // Sign: another handle, a seed that does not open, and a counter, context or message whose content fails.
    assert_eq!(refusal(Online, 0, false, |m| m[0] ^= 1), "Refused");
    assert_eq!(refusal(Online, 0, false, |m| m[64] ^= 1), "Coordinator");
    assert_eq!(refusal(Online, 0, false, |m| m[64 + 48] ^= 1), "Coordinator");
    assert_eq!(refusal(Online, 0, false, |m| m[160] ^= 1), "Refused");
    assert_eq!(refusal(Online, 0, false, |m| m[163] ^= 1), "Refused");
    assert_eq!(refusal(Online, 0, false, |m| m.push(0)), "Refused");
    assert_eq!(refusal(Online, 0, false, |m| m.truncate(164)), "Malformed");
    // A context of 190 bytes.
    let long = |m: &mut Vec<u8>| {
        m[162] = 190;
        m.resize(400, 0);
    };
    assert_eq!(refusal(Online, 0, false, long), "Malformed");
    // A total that differs from the coordinator's gives another digest, whose content fails at Sign.
    assert_eq!(altered(Offline, 1, false, |m| m[200] ^= 1), (Err("Refused".into()), 4));
}

#[test]
fn the_coordinator_names_a_value_that_fails() {
    use Phase::{Offline, Online};
    assert_eq!(refusal(Offline, 0, true, |m| m.truncate(1000)), "Party(2)");
    assert_eq!(refusal(Offline, 1, true, |m| m[47] ^= 1), "Party(2)");
    assert_eq!(refusal(Offline, 1, true, |m| m.push(0)), "Party(2)");
    // A spare bit among the nine accept bits, a cut to 100 bytes, and a response with a value above q.
    assert_eq!(refusal(Online, 0, true, |m| m[1] ^= 128), "Party(2)");
    assert_eq!(refusal(Online, 0, true, |m| m.truncate(100)), "Party(2)");
    assert_eq!(refusal(Online, 0, true, |m| m[2..5].fill(255)), "Party(2)");
}

#[test]
fn wrong_responses_and_commitments_fail_a_session_with_no_name() {
    let responses = |m: &mut Vec<u8>| (2..m.len()).step_by(5152).for_each(|at| m[at] ^= 1);
    let commitments = |m: &mut Vec<u8>| (64..64 + 2560 * 9).step_by(2560).for_each(|at| m[at + 1] ^= 2);
    for (phase, change) in [(Phase::Online, responses as fn(&mut Vec<u8>)), (Phase::Offline, commitments)] {
        let (signed, rounds) = altered(phase, 0, true, change);
        assert!(signed.is_ok() && rounds == 7);
    }
}

#[test]
fn the_plain_form_gives_ordinary_signatures_in_two_rounds() {
    for (n, signers, ctx) in [(3, &[0, 2][..], &b""[..]), (5, &[1, 3, 4][..], &[7; 255][..])] {
        let mut meter = Meter::new(n);
        let (pk, sig) = run_as(Suite::Plain87, &mut meter, n, signers, ctx).unwrap();
        stock::assert_verifies(&pk, ctx, b"message 0", &sig);
        // Offer and Commit, then Sign.
        assert_eq!((meter.of(Phase::Offline).rounds, meter.of(Phase::Online).rounds), (2, 1));
    }
    assert_eq!(run_as(Suite::Plain87, &mut Meter::new(3), 3, &[0, 1], &[7; 256]).unwrap_err(), "Refused");
}

#[test]
fn a_signer_of_the_plain_form_refuses_a_wrong_request() {
    let sign = |change| altered_as(Suite::Plain87, Phase::Online, 0, false, change);
    assert!(sign(|_| ()).0.is_ok());
    // Another handle, a list without the own digest, and a digest, total, salt, context or message whose content fails.
    let changes: [fn(&mut Vec<u8>); 6] = [
        |m| m[0] ^= 1,
        |m| m[64] ^= 1,
        |m| m[200] ^= 1,
        |m| m[192 + 2560 * 6 + 4608 * 24] ^= 1,
        |m| m[192 + 2560 * 6 + 4608 * 24 + 33] ^= 1,
        |m| m.push(0),
    ];
    for change in changes {
        assert_eq!(sign(change), (Err("Refused".into()), 3));
    }
    assert_eq!(sign(|m| m[128] ^= 1), (Err("Coordinator".into()), 3));
    assert_eq!(sign(|m| m.truncate(1000)), (Err("Malformed".into()), 3));
    // A content that passes, on a list in which the own digest was changed.
    let listed = altered_as(Suite::Plain87, Phase::Offline, 0, true, |m| m[0] ^= 1);
    assert_eq!(listed, (Err("Coordinator".into()), 3));
}

/// The seed that opens a digest never leaves in the plain form, and neither form takes the other's steps.
#[test]
fn each_form_refuses_the_steps_of_the_other() {
    for suite in [Suite::Plain87, Suite::Stamped87] {
        let (data, parties) =
            common::keygen(&mut Meter::new(2), suite, false, 2, 2, Seeds::Fixed("steps")).unwrap();
        let (group, signer) = (rime::group(&parties[0].description, &data).unwrap(), |i: usize| {
            parties[i].signer.as_ref().unwrap()
        });
        let batch = || {
            let (offers, handles): (Vec<_>, Vec<_>) = (0..2).map(|i| signer(i).offer(&[1; 48])).unzip();
            let (batch, asked) = Batch::begin(&group, 3, &handles, &[[2; 32]; 2]).unwrap();
            let made =
                offers.into_iter().enumerate().map(|(i, o)| signer(i).commit_once(o, &asked[i], &[3; 48]));
            let (mut drawn, values): (Vec<_>, Vec<_>) = made.map(|x| x.unwrap()).map(|x| (x.0, x.2)).unzip();
            (drawn.remove(0), batch.committed(&group, &values).unwrap().0)
        };
        let (plain, (drawn, listed)) = (suite == Suite::Plain87, batch());
        assert_eq!(signer(0).bind(drawn, &listed.bind()[0]).is_err(), plain);
        assert_eq!(listed.sign_plain(&group, &[4; 32], b"", b"m").is_ok(), plain);
        let named = batch().1.bound(&group, &[vec![0; 48], vec![0; 48]]).err();
        assert_eq!(named, Some(if plain { Abort::Refused } else { Abort::Party(1) }));
    }
}

/// The hedge of the shared rig refuses another handle first, so this test calls Commit itself.
#[test]
fn commit_refuses_another_handle_beside_a_twin() {
    for suite in [Suite::Plain87, Suite::Stamped87] {
        let (data, parties) =
            common::keygen(&mut Meter::new(2), suite, false, 2, 2, Seeds::Fixed("steps")).unwrap();
        let group = rime::group(&parties[0].description, &data).unwrap();
        let signer = |i: usize| parties[i].signer.as_ref().unwrap();
        for (at, bit) in [(0, 0), (0, 1), (63, 128)] {
            let (mut offers, handles): (Vec<_>, Vec<_>) = (0..2).map(|i| signer(i).offer(&[1; 48])).unzip();
            let mut asked = Batch::begin(&group, 3, &handles, &[[2; 32]; 2]).unwrap().1;
            asked[0][at] ^= bit;
            let refused = signer(0).commit_once(offers.remove(0), &asked[0], &[3; 48]).err();
            assert_eq!(refused, (bit != 0).then_some(Abort::Refused), "{suite:?} {at}");
        }
    }
}

#[test]
fn the_plain_coordinator_refuses_a_context_of_256_bytes() {
    let (data, p) =
        common::keygen(&mut Meter::new(2), Suite::Plain87, false, 2, 2, Seeds::Fixed("plain")).unwrap();
    let g = rime::group(&p[0].description, &data).unwrap();
    let x = [p[0].signer.as_ref().unwrap(), p[1].signer.as_ref().unwrap()];
    let ((o1, h1), (o2, h2)) = (x[0].offer(&[1; 48]), x[1].offer(&[2; 48]));
    let (batch, q) = Batch::begin(&g, 3, &[h1, h2], &[[1; 32], [2; 32]]).unwrap();
    let values =
        [(x[0], o1, &q[0]), (x[1], o2, &q[1])].map(|(x, o, q)| x.commit_once(o, q, &[3; 48]).unwrap().2);
    let listed = batch.committed(&g, &values).unwrap().0;
    assert_eq!(listed.sign_plain(&g, &[5; 32], &[7; 256], b"m").err(), Some(Abort::Refused));
}
