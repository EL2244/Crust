//! A source that always gives the same fresh bytes is stopped at Commit in each form, and a sound source passes. A
//! restored snapshot that holds an offer draws other nonces under a hedged salt.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{
    Abort, Batch, ClearCoordinator, ClearGroup, ClearSigner, Form, OpenCoordinator, Session, Suite,
    unless_stuck,
};

/// The guarded Commit of party 1, whose offer came from the bytes 1 and whose next offer comes from next.
fn commit(suite: Suite, next: u8) -> Result<(), Abort> {
    let (data, parties) =
        common::keygen(&mut Meter::new(3), suite, false, 2, 3, Seeds::Fixed("stuck")).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let x = rime::Signer::recover(&parties[0].seed, &parties[0].description, &data).unwrap();
    let (salts, next) = ([[1; 32], [2; 32]], [next; 48]);
    match suite.form() {
        Form::Open => {
            let (mut s, x) =
                (OpenCoordinator::new(&g, &[1, 2, 3])?, common::open_key(2, 3, Seeds::Fixed("stuck")).1);
            let q = s.offer(&g, &salts)?;
            let ((offer, h1), h2) = (x[0].offer(&q[0], &[1; 48])?, x[1].offer(&q[1], &[1; 48])?.1);
            let q = s.begin(&g, &[h1, h2], &salts)?;
            unless_stuck(&q[0], x[0].commit(offer, &q[0], &next)).map(|_| ())
        }
        Form::Stamped | Form::Plain => {
            let (offer, hd) = x.offer(&[1; 48]);
            let q = Batch::begin(&g, 3, &[hd, vec![2; 64]], &salts)?.1;
            unless_stuck(&q[0], x.commit_once(offer, &q[0], &next)).map(|_| ())
        }
        _ => {
            let (offer, hd) = x.offer(&[1; 48]);
            let q = Session::begin(&g, 3, &[hd, vec![2; 64]], &salts)?.1;
            unless_stuck(&q[0], x.commit(offer, &q[0], &next)).map(|_| ())
        }
    }
}

#[test]
fn a_stuck_source_is_refused_and_a_sound_one_passes() {
    use Suite::{Flags65, Masked65, Open65, Plain87, Stamped87};
    for suite in [Masked65, Flags65, Open65, Stamped87, Plain87] {
        assert_eq!([commit(suite, 1), commit(suite, 2)], [Err(Abort::Refused), Ok(())], "{suite:?}");
    }
}

/// In the clear form the handle names the mode and the seeds do not, so Commit itself compares the seeds.
#[test]
fn the_clear_form_refuses_a_stuck_source_whatever_the_next_mode() {
    let (data, parties) =
        common::keygen(&mut Meter::new(3), Suite::Clear65, false, 2, 3, Seeds::Fixed("stuck")).unwrap();
    let (p, salts) = (&parties[0], [[1; 32], [2; 32]]);
    let c = ClearGroup::new(&p.description, &data).unwrap();
    let x = ClearSigner::recover(&p.seed, &p.description, &data).unwrap();
    for (mode, next, end) in
        [(0, 1, Err(Abort::Refused)), (1, 1, Err(Abort::Refused)), (0, 2, Ok(())), (1, 2, Ok(()))]
    {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 0, &salts).unwrap();
        let (offer, hd) = x.offer(&q[0], &[1; 48]).unwrap();
        let other = common::frame(c.group().gid(), 2, 1, &q[1], &[2; 64]);
        let q = s.begin(&c, &[hd, other], &salts, mode).unwrap();
        assert_eq!(x.commit(offer, &q[0], &[next; 48]).map(|_| ()), end);
    }
}

#[test]
fn a_restored_snapshot_repeats_its_nonces_unless_the_salt_is_hedged() {
    for suite in [Suite::Masked65, Suite::Flags65, Suite::Stamped87, Suite::Plain87] {
        let (_, parties) =
            common::keygen(&mut Meter::new(3), suite, false, 2, 3, Seeds::Fixed("stuck")).unwrap();
        let (x, once) =
            (parties[0].signer.as_ref().unwrap(), [Form::Stamped, Form::Plain].contains(&suite.form()));
        // The reply, less the next handle, of the offer in the snapshot, where the source now gives the byte now.
        let reply = |hedged: bool, now: u8| {
            let (offer, hd) = x.offer(&[1; 48]);
            let mut q = [&hd[..], &[7; 32], if once { &[3, 0][..] } else { &[] }].concat();
            if hedged {
                q = x.hedged(&offer, &q, &[now; 32]).unwrap();
            }
            let out = if once {
                x.commit_once(offer, &q, &[now; 48]).unwrap().2
            } else {
                x.commit(offer, &q, &[now; 48]).unwrap().2
            };
            out[..out.len() - 64].to_vec()
        };
        assert!(reply(false, 2) == reply(false, 3) && reply(true, 2) != reply(true, 3), "{suite:?}");
        assert_eq!(x.hedged(&x.offer(&[1; 48]).0, &[0; 95], &[0; 32]), Err(Abort::Malformed));
    }
    let (data, parties) =
        common::keygen(&mut Meter::new(3), Suite::Open65, false, 2, 3, Seeds::Fixed("stuck")).unwrap();
    let x = rime::Signer::recover(&parties[0].seed, &parties[0].description, &data).unwrap();
    let (offer, hd) = x.offer(&[1; 48]);
    assert_eq!(x.hedged(&offer, &[&hd[..], &[0; 34]].concat(), &[0; 32]), Err(Abort::Refused));
}
