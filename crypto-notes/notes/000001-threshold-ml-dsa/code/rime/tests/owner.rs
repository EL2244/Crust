//! A state belongs to one key and party: a host with states of two keys cannot carry one key's state into another
//! key's step. The controls carry each state into its own key's step.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Abort, Group, Session, Signer, Suite};

/// Two keys under one suite, each from seeds of its own, with its group and its three parties.
fn two_keys(suite: Suite) -> [(Group, Vec<common::Party>); 2] {
    let key = |label| {
        let (data, parties) =
            common::keygen(&mut Meter::new(3), suite, false, 2, 3, Seeds::Fixed(label)).unwrap();
        (rime::group(&parties[0].description, &data).unwrap(), parties)
    };
    [key("owner x"), key("owner y")]
}

/// A Commit request of key g for signers 1 and 2, where signer 1 offers h1.
fn request(g: &Group, p: &Signer, h1: Vec<u8>) -> Vec<u8> {
    let h2 = p.offer(&[4; 48]).1;
    Session::begin(g, 0b011, &[h1, h2], &[[1; 32], [2; 32]]).unwrap().1.remove(0)
}

#[test]
fn an_offer_of_one_key_is_refused_by_another() {
    let [(gx, px), (gy, py)] = two_keys(Suite::Masked65);
    let (x1, y1) = (px[0].signer.as_ref().unwrap(), py[0].signer.as_ref().unwrap());
    let (offer, hd) = x1.offer(&[3; 48]);
    assert_eq!(
        y1.commit(offer, &request(&gy, py[1].signer.as_ref().unwrap(), hd.clone()), &[5; 48]).err(),
        Some(Abort::Refused)
    );
    let (offer, hd) = x1.offer(&[3; 48]);
    assert!(x1.commit(offer, &request(&gx, px[1].signer.as_ref().unwrap(), hd), &[5; 48]).is_ok());
}

/// A state after the accept bits of key x for signer 1, with the request that Respond would take.
fn flagged(gx: &Group, px: &[common::Party]) -> Option<(rime::Flagged, Vec<u8>)> {
    let (p1, p2) = (px[0].signer.as_ref().unwrap(), px[1].signer.as_ref().unwrap());
    for n in 0..16u8 {
        let (o1, h1) = p1.offer(&[n; 48]);
        let (o2, h2) = p2.offer(&[n + 100; 48]);
        let (mut s, requests) = Session::begin(gx, 0b011, &[h1, h2], &[[n; 32], [n + 1; 32]]).unwrap();
        let (c1, _, v1) = p1.commit(o1, &requests[0], &[7; 48]).unwrap();
        let (c2, _, v2) = p2.commit(o2, &requests[1], &[8; 48]).unwrap();
        s.committed(gx, &[v1, v2]).unwrap();
        let reveals = s.reveal(b"", b"owner").unwrap();
        let (r1, x1) = p1
            .reveal(p1.read_reveal(c1, &reveals[0]).unwrap(), p1.group().gid(), 0b011, b"", b"owner")
            .unwrap();
        let (r2, x2) = p2
            .reveal(p2.read_reveal(c2, &reveals[1]).unwrap(), p2.group().gid(), 0b011, b"", b"owner")
            .unwrap();
        let signs = s.revealed(gx, &[x1, x2]).unwrap();
        let (f1, b1) = p1.flag(r1, &signs[0]).unwrap();
        let (_, b2) = p2.flag(r2, &signs[1]).unwrap();
        if let Some(requests) = s.flagged(gx, &[b1, b2]).unwrap() {
            return Some((f1, requests[0].clone()));
        }
    }
    None
}

#[test]
fn a_state_after_the_accept_bits_is_refused_by_another_key() {
    let [(gx, px), (_, py)] = two_keys(Suite::Flags65);
    let (state, request) = flagged(&gx, &px).unwrap();
    assert_eq!(py[0].signer.as_ref().unwrap().respond_to(state, &request).err(), Some(Abort::Refused));
    let (state, request) = flagged(&gx, &px).unwrap();
    assert!(px[0].signer.as_ref().unwrap().respond_to(state, &request).is_ok());
}
