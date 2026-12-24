//! A coordinator's session serves the key under which it began: each call on a session refuses the group of
//! another key. The twin runs all calls under the own group.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{
    Abort, Batch, ClearCoordinator, ClearGroup, ClearSigner, Form, Group, Judged, OpenCoordinator, Session,
    Suite,
};

const SALTS: [[u8; 32]; 2] = [[1; 32], [2; 32]];
type Key = (Vec<u8>, Vec<common::Party>);

fn key(suite: Suite, label: &'static str) -> Key {
    common::keygen(&mut Meter::new(3), suite, false, 2, 3, Seeds::Fixed(label)).unwrap()
}

/// A session of parties 1 and 2, in which the coordinator's call number k takes the group by(k).
fn calls<'a>(own: &Key, by: impl Fn(usize) -> &'a Group) -> Result<(), Abort> {
    let form = by(0).row().form();
    if form == Form::Open {
        let (one, two) = (own.1[0].open.as_ref().unwrap(), own.1[1].open.as_ref().unwrap());
        let mut s = OpenCoordinator::new(by(0), &[1, 2, 3])?;
        let q = s.offer(by(1), &SALTS)?;
        let ((o1, h1), (o2, h2)) = (one.offer(&q[0], &[1; 48])?, two.offer(&q[1], &[2; 48])?);
        let q = s.begin(by(2), &[h1, h2], &SALTS)?;
        let (a, b) = (one.commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
        s.committed(by(3), &[a.2, b.2])?;
        let q = s.reveal(by(4), b"", b"m", &[5; 32])?;
        let a = one.reveal(one.read_reveal(a.0, &q[0])?, by(0).gid(), 3, b"", b"m")?;
        let q = s.request_pair(by(5), 1, &a.1)?;
        let b = two.reveal_and_sign(two.read_pair(b.0, &q)?, by(0).gid(), 3, b"", b"m")?;
        let q = s.revealed(by(6), &[vec![], b])?;
        return s.signed(by(7), &[one.sign(a.0, &q[0])?, vec![]]).map(|_| ());
    }
    let (one, two) = (own.1[0].signer.as_ref().unwrap(), own.1[1].signer.as_ref().unwrap());
    let ((o1, h1), (o2, h2)) = (one.offer(&[1; 48]), two.offer(&[2; 48]));
    if form == Form::Stamped || form == Form::Plain {
        let (batch, q) = Batch::begin(by(0), 3, &[h1, h2], &SALTS)?;
        let (a, b) = (one.commit_once(o1, &q[0], &[3; 48])?, two.commit_once(o2, &q[1], &[4; 48])?);
        let listed = batch.committed(by(1), &[a.2, b.2])?.0;
        let signing = if form == Form::Plain {
            listed.sign_plain(by(2), &[5; 32], b"", b"m")?.0
        } else {
            let q = listed.bind();
            let seeds = [one.bind(a.0, &q[0])?.1, two.bind(b.0, &q[1])?.1];
            listed.bound(by(2), &seeds)?.sign(by(4), b"", b"m").map_err(|e| e.abort)?.0
        };
        return signing.signed(by(3), &vec![vec![0; by(0).row().attempts().div_ceil(8)]; 2]).map(|_| ());
    }
    let (mut s, q) = Session::begin(by(0), 3, &[h1, h2], &SALTS)?;
    let (a, b) = (one.commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
    s.committed(by(1), &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    let a = one.reveal(one.read_reveal(a.0, &q[0])?, one.group().gid(), 3, b"", b"m")?;
    let b = two.reveal(two.read_reveal(b.0, &q[1])?, two.group().gid(), 3, b"", b"m")?;
    s.pair_request(by(2), 1, &q[1], &a.1)?;
    let q = s.revealed(by(3), &[a.1, b.1])?;
    if form == Form::Masked {
        return s.signed(by(4), &[one.sign(a.0, &q[0])?, two.sign(b.0, &q[1])?]).map(|_| ());
    }
    let (a, b) = (one.flag(a.0, &q[0])?, two.flag(b.0, &q[1])?);
    let q = s.flagged(by(4), &[a.1, b.1])?.expect("an attempt that both accept");
    s.responded(by(5), &[one.respond_to(a.0, &q[0])?, two.respond_to(b.0, &q[1])?]).map(|_| ())
}

#[test]
fn each_call_of_a_coordinator_refuses_the_group_of_another_key() {
    use Suite::{Flags65, Masked65, Open65, Plain87, Stamped87};
    for (suite, last) in [(Masked65, 4), (Flags65, 5), (Open65, 7), (Stamped87, 4), (Plain87, 3)] {
        let (x, y) = (key(suite, "groups x"), key(suite, "groups y"));
        let group = |k: &Key| rime::group(&k.1[0].description, &k.0).unwrap();
        let (own, other) = (group(&x), group(&y));
        for at in 1..=last + 1 {
            let end = calls(&x, |k| if k == at { &other } else { &own });
            assert_eq!(end, if at > last { Ok(()) } else { Err(Abort::Refused) }, "{suite:?}, call {at}");
        }
    }
}

#[test]
fn so_does_each_call_in_the_clear_form() {
    let (x, y) = (key(Suite::Clear65, "groups x"), key(Suite::Clear65, "groups y"));
    let group = |k: &Key| ClearGroup::new(&k.1[0].description, &k.0).unwrap();
    let signer = |i: usize| ClearSigner::recover(&x.1[i].seed, &x.1[i].description, &x.0).unwrap();
    let (own, other, one, two) = (group(&x), group(&y), signer(0), signer(1));
    let calls = |at: usize| {
        let by = |k| if k == at { &other } else { &own };
        let mut s = ClearCoordinator::new(&own, &[1, 2, 3])?;
        let q = s.offer(by(1), 0, &SALTS)?;
        let ((o1, h1), (o2, h2)) = (one.offer(&q[0], &[1; 48])?, two.offer(&q[1], &[2; 48])?);
        let q = s.begin(by(2), &[h1, h2], &SALTS, 0)?;
        let (a, b) = (one.commit(o1, &q[0], &[3; 48])?, two.commit(o2, &q[1], &[4; 48])?);
        s.committed(by(3), &[a.2, b.2])?;
        let q = s.reveal(by(4), b"", b"m", &[5; 32])?;
        let a = one.reveal(one.read_reveal(a.0, &q[0])?, one.group().gid(), 3, b"", b"m")?;
        let q = s.request_pair(by(5), 1, &a.1)?;
        let b = two.reveal_and_sign(two.read_pair(b.0, &q)?, two.group().gid(), 3, b"", b"m")?;
        let Judged::Passed(q) = s.revealed(by(6), &[vec![], b.1?])? else { panic!("no dispute") };
        s.signed(by(7), &[one.sign(a.0, &q[0]).1?, vec![]]).map(|_| ())
    };
    for at in 1..=8 {
        assert_eq!(calls(at), if at > 7 { Ok(()) } else { Err(Abort::Refused) }, "call {at}");
    }
}

#[test]
fn a_silent_local_signer_is_not_convicted_by_the_request_to_its_peer() {
    let (g, x) = common::open_key(2, 3, Seeds::Fixed("groups x"));
    for (value, end) in [(0, Abort::Nobody), (1, Abort::Party(1))] {
        let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
        let q = s.offer(&g, &SALTS).unwrap();
        let ((o1, h1), (o2, h2)) =
            (x[0].offer(&q[0], &[1; 48]).unwrap(), x[1].offer(&q[1], &[2; 48]).unwrap());
        let q = s.begin(&g, &[h1, h2], &SALTS).unwrap();
        let a = x[0].commit(o1, &q[0], &[3; 48]).unwrap().2;
        s.committed(&g, &[a, x[1].commit(o2, &q[1], &[4; 48]).unwrap().2]).unwrap();
        let q = s.reveal(&g, b"", b"m", &[5; 32]).unwrap();
        let reply = if value == 0 { vec![] } else { common::frame(g.gid(), 1, 3, &q[0], &[0]) };
        assert_eq!(s.request_pair(&g, 1, &reply).err(), Some(end));
    }
}
