//! The clear form from outside the crate: signatures in both modes, approval, states of another key, and a dispute.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use harness::stock::verifies;
use rime::{Abort, ClearCoordinator, ClearGroup, ClearSigner, Judged, Options, Relay, Suite};

#[test]
fn the_clear_form_signs_in_both_modes() {
    let sizes =
        [(Suite::Clear65, 2, 3), (Suite::Clear65, 3, 5), (Suite::Clear87, 2, 2), (Suite::Clear87, 3, 4)];
    for (suite, t, n) in sizes {
        for mode in [0, 1] {
            let made =
                common::run_clear(&mut Meter::new(n), suite, t, n, mode, 2, Seeds::Fixed("clear")).unwrap();
            assert!(verifies(&made.pk, b"", &made.message, &made.signature));
            assert!(!verifies(&made.pk, b"", b"another", &made.signature));
        }
    }
}

fn key(suite: Suite, label: &'static str) -> (Vec<u8>, Vec<common::Party>) {
    common::keygen(&mut Meter::new(3), suite, false, 2, 3, Seeds::Fixed(label)).unwrap()
}

#[test]
fn a_false_complaint_ends_in_the_conviction_of_its_maker() {
    let (data, parties) = key(Suite::Clear65, "clear");
    let end =
        common::sign_clear(&mut Meter::new(3), &data, &parties, &[0, 2], 0, true, 1, Seeds::Fixed("clear"));
    assert_eq!(end.err().unwrap(), "Verdict { convicted: 4, suspects: 0 }");
}

#[test]
fn the_forms_and_their_options_stay_apart() {
    for (suite, clear) in [(Suite::Masked65, false), (Suite::Clear65, true)] {
        let (data, parties) = key(suite, "clear forms");
        let p = &parties[0];
        let x = rime::Signer::recover(&p.seed, &p.description, &data).unwrap();
        assert_eq!(ClearSigner::recover(&p.seed, &p.description, &data).is_ok(), clear);
        let (offer, hd) = x.offer(&[1; 48]);
        assert_eq!(x.commit(offer, &[&hd[..], &[0; 32]].concat(), &[2; 48]).is_ok(), !clear);
    }
    let keys: Vec<_> = (1..4).map(|i| rime::identity_key(&[i; 32]).unwrap()).collect();
    let taken = |bound, wanted, attempts| {
        Relay::new(&rime::describe_with(Suite::Clear65, Options { bound, wanted, attempts }, 3, b"", &keys))
            .is_ok()
    };
    assert_eq!(
        [taken(false, false, 0), taken(true, false, 0), taken(false, true, 0), taken(false, false, 9)],
        [true, false, false, false]
    );
    assert_eq!(
        [14, 15, 16, 17, 18, 19, 20].map(Suite::of),
        [Some(Suite::Clear65), Some(Suite::Shaped65), Some(Suite::Clear87), Some(Suite::Shaped87)]
            .into_iter()
            .chain([Some(Suite::ShapedFlags65), Some(Suite::ShapedFlags87), None])
            .collect::<Vec<_>>()[..]
    );
}

/// A session of parties 1 and 2, in which by(k) runs step number k on the state of party 1, which approves a set, a
/// context and a message.
fn steps<'a>(
    c: &ClearGroup,
    two: &ClearSigner,
    by: impl Fn(usize) -> &'a ClearSigner,
    approved: (u16, &[u8], &[u8]),
) -> Result<(), Abort> {
    let mut s = ClearCoordinator::new(c, &[1, 2, 3])?;
    let q = s.offer(c, 1, &[[7; 32], [8; 32]])?;
    let ((o1, h1), (o2, h2)) = (by(0).offer(&q[0], &[1; 48])?, two.offer(&q[1], &[2; 48])?);
    let q = s.begin(c, &[h1, h2], &[[1; 32], [2; 32]], 1)?;
    let (a, b) = (by(1).commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(c, &[a.2, b.2])?;
    let q = s.reveal(c, b"", b"m", &[5; 32])?;
    let a = by(3).reveal(
        by(2).read_reveal(a.0, &q[0])?,
        by(3).group().gid(),
        approved.0,
        approved.1,
        approved.2,
    )?;
    let b = two.reveal(two.read_reveal(b.0, &q[1])?, two.group().gid(), 3, b"", b"m")?;
    let Judged::Passed(q) = s.revealed(c, &[a.1, b.1])? else { panic!("no dispute") };
    by(4).sign(a.0, &q[0]).1.map(|_| ())
}

#[test]
fn each_step_takes_the_own_state_and_reveal_the_approved_values() {
    let signer = |(data, parties): &(Vec<u8>, Vec<common::Party>), i: usize| {
        ClearSigner::recover(&parties[i].seed, &parties[i].description, data).unwrap()
    };
    let (x, y) = (key(Suite::Clear65, "clear x"), key(Suite::Clear65, "clear y"));
    let (c, one, two) = (ClearGroup::new(&x.1[0].description, &x.0).unwrap(), signer(&x, 0), signer(&x, 1));
    for other in [&signer(&y, 0), &two] {
        for at in 1..=5 {
            let end = steps(&c, &two, |k| if k == at { other } else { &one }, (3, b"", b"m"));
            assert_eq!(end, if at > 4 { Ok(()) } else { Err(Abort::Refused) }, "step {at}");
        }
    }
    for approved in [(5, &b""[..], &b"m"[..]), (3, b"c", b"m"), (3, b"", b"n")] {
        assert_eq!(steps(&c, &two, |_| &one, approved), Err(Abort::Refused));
    }
}

/// A false seed of the local signer makes the remote Sign abort. The remote signer keeps its record and can attest.
#[test]
fn the_record_outlives_a_failed_sign_in_the_order_for_two_signers() {
    let x = key(Suite::Clear65, "clear x");
    let c = ClearGroup::new(&x.1[0].description, &x.0).unwrap();
    let (one, two, gid) = (x.1[0].clear.as_ref().unwrap(), x.1[1].clear.as_ref().unwrap(), c.group().gid());
    for (change, msg) in [(0, b"m"), (1, b"m"), (0, b"n")] {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 0, &[[7; 32], [8; 32]]).unwrap();
        let ((o1, h1), (o2, h2)) = (one.offer(&q[0], &[1; 48]).unwrap(), two.offer(&q[1], &[2; 48]).unwrap());
        let (hd, q) = (h2[64..].to_vec(), s.begin(&c, &[h1, h2], &[[1; 32], [2; 32]], 0).unwrap());
        let (a, b) = (one.commit(o1, &q[0], &[3; 48]).unwrap(), two.commit(o2, &q[1], &[4; 48]).unwrap());
        s.committed(&c, &[a.2, b.2]).unwrap();
        let q = s.reveal(&c, b"", b"m", &[5; 32]).unwrap();
        let early = one.reveal(one.read_reveal(a.0, &q[0]).unwrap(), gid, 3, b"", b"m").unwrap().1;
        let mut request = s.request_pair(&c, 1, &early).unwrap();
        // The request ends with the seed of 48 bytes and the tag of 32 bytes.
        let at = request.len() - 80;
        request[at] ^= change;
        match two.reveal_and_sign(two.read_pair(b.0, &request).unwrap(), gid, 3, b"", msg) {
            Ok((record, reply)) => {
                assert_eq!((msg, reply.err()), (b"m", (change == 1).then_some(Abort::Coordinator)));
                assert!(two.attest(record, &[&hd[..], &[1, 0, 4]].concat(), &[6; 32]).is_ok());
            }
            // Reveal refuses another message, and no record is formed.
            Err(e) => assert_eq!((msg, e), (b"n", Abort::Refused)),
        }
    }
}

#[test]
fn commit_takes_the_own_handle_at_the_own_place_alone() {
    let x = key(Suite::Clear65, "clear x");
    let signer = |i: usize| ClearSigner::recover(&x.1[i].seed, &x.1[i].description, &x.0).unwrap();
    let (c, both) = (ClearGroup::new(&x.1[0].description, &x.0).unwrap(), [signer(0), signer(1)]);
    // The list of handles follows the own handle, the salt and the set.
    for (who, swapped) in [(0, false), (0, true), (1, false), (1, true)] {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 1, &[[7; 32], [8; 32]]).unwrap();
        let (o1, h1) = both[0].offer(&q[0], &[1; 48]).unwrap();
        let (o2, h2) = both[1].offer(&q[1], &[2; 48]).unwrap();
        let mut q = s.begin(&c, &[h1, h2], &[[1; 32], [2; 32]], 1).unwrap();
        if swapped {
            q[who][98..226].rotate_left(64);
        }
        let end = both[who].commit(if who == 0 { o1 } else { o2 }, &q[who], &[3; 48]).err();
        assert_eq!(end, swapped.then_some(Abort::Refused), "party {who}");
    }
}
