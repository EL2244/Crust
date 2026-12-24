//! The call that binds a party to a message takes the approved key, signer set, context and message from its caller,
//! and refuses another key or a request that names other values. The controls approve what the request names.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::shaped::ShapedSigner;
use rime::{Abort, Batch, ClearCoordinator, ClearGroup, Digest, Form};
use rime::{OpenCoordinator, Options, Session, Suite};

#[test]
fn reveal_refuses_a_request_for_another_message_or_set() {
    let seeds = Seeds::Fixed("approval");
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Masked65, false, 2, 3, seeds).unwrap();
    let g = rime::group(&parties[0].description, &data).unwrap();
    let (p1, p2) = (parties[0].signer.as_ref().unwrap(), parties[1].signer.as_ref().unwrap());
    let cases: [(u16, &[u8], &[u8], bool); 4] = [
        (0b011, b"", b"approved", true),
        (0b011, b"", b"another", false),
        (0b101, b"", b"approved", false),
        (0b011, b"ctx", b"approved", false),
    ];
    for (n, (set, ctx, msg, passes)) in cases.into_iter().enumerate() {
        let (o1, h1) = p1.offer(&[n as u8; 48]);
        let (o2, h2) = p2.offer(&[n as u8 + 100; 48]);
        let (mut s, requests) = Session::begin(&g, 0b011, &[h1, h2], &[[1; 32], [2; 32]]).unwrap();
        let (c1, _, v1) = p1.commit(o1, &requests[0], &[3; 48]).unwrap();
        let (_, _, v2) = p2.commit(o2, &requests[1], &[4; 48]).unwrap();
        s.committed(&g, &[v1, v2]).unwrap();
        let reveals = s.reveal(b"", b"approved").unwrap();
        let q = p1.read_reveal(c1, &reveals[0]).unwrap();
        let revealed = p1.reveal(q, p1.group().gid(), set, ctx, msg);
        assert_eq!(revealed.is_ok(), passes);
        if !passes {
            assert_eq!(revealed.err(), Some(Abort::Refused));
        }
    }
}

const SALTS: [[u8; 32]; 2] = [[1; 32], [2; 32]];

/// The step that takes the approval, under the name gid, alone or at once with Sign. It runs at the party by, on the
/// state of party 2.
fn approve(
    data: &[u8],
    p: &[common::Party],
    by: &common::Party,
    gid: &Digest,
    pair: bool,
) -> Result<(), Abort> {
    let g = rime::group(&p[0].description, data)?;
    let own = g.gid();
    if let (Some(x), Some(y)) = (&p[0].shaped, &p[1].shaped) {
        return shaped(&g, x, y, by.shaped.as_ref().unwrap(), gid, 3, pair);
    }
    if g.row().form() == Form::Clear {
        let c = ClearGroup::new(&p[0].description, data)?;
        let [x, y, z] = [&p[0], &p[1], by].map(|p| p.clear.as_ref().unwrap());
        let mut s = ClearCoordinator::new(&c, &[1, 2])?;
        let q = s.offer(&c, 0, &SALTS)?;
        let ((o1, h1), (o2, h2)) = (x.offer(&q[0], &[1; 48])?, y.offer(&q[1], &[2; 48])?);
        let q = s.begin(&c, &[h1, h2], &SALTS, 0)?;
        let (a, b) = (x.commit(o1, &q[0], &[3; 48])?, y.commit(o2, &q[1], &[4; 48])?);
        s.committed(&c, &[a.2, b.2])?;
        let q = s.reveal(&c, b"", b"m", &[5; 32])?;
        if !pair {
            return z.reveal(y.read_reveal(b.0, &q[1])?, gid, 3, b"", b"m").map(drop);
        }
        let early = x.reveal(x.read_reveal(a.0, &q[0])?, own, 3, b"", b"m")?.1;
        let q = y.read_pair(b.0, &s.request_pair(&c, 1, &early)?)?;
        return z.reveal_and_sign(q, gid, 3, b"", b"m")?.1.map(drop);
    }
    if g.row().form() == Form::Open {
        let [x, y, z] = [&p[0], &p[1], by].map(|p| p.open.as_ref().unwrap());
        let mut s = OpenCoordinator::new(&g, &[1, 2])?;
        let q = s.offer(&g, &SALTS)?;
        let ((o1, h1), (o2, h2)) = (x.offer(&q[0], &[1; 48])?, y.offer(&q[1], &[2; 48])?);
        let q = s.begin(&g, &[h1, h2], &SALTS)?;
        let (a, b) = (x.commit(o1, &q[0], &[3; 48])?, y.commit(o2, &q[1], &[4; 48])?);
        s.committed(&g, &[a.2, b.2])?;
        let q = s.reveal(&g, b"", b"m", &[5; 32])?;
        if !pair {
            return z.reveal(y.read_reveal(b.0, &q[1])?, gid, 3, b"", b"m").map(drop);
        }
        let early = x.reveal(x.read_reveal(a.0, &q[0])?, own, 3, b"", b"m")?.1;
        let q = y.read_pair(b.0, &s.request_pair(&g, 1, &early)?)?;
        return z.reveal_and_sign(q, gid, 3, b"", b"m").map(drop);
    }
    let [x, y, z] = [&p[0], &p[1], by].map(|p| p.signer.as_ref().unwrap());
    let ((o1, h1), (o2, h2)) = (x.offer(&[1; 48]), y.offer(&[2; 48]));
    if matches!(g.row().form(), Form::Stamped | Form::Plain) {
        let (batch, q) = Batch::begin(&g, 3, &[h1, h2], &SALTS)?;
        let (a, b) = (x.commit_once(o1, &q[0], &[3; 48])?, y.commit_once(o2, &q[1], &[4; 48])?);
        let listed = batch.committed(&g, &[a.2, b.2])?.0;
        if g.row().form() == Form::Plain {
            let q = listed.sign_plain(&g, &[5; 32], b"", b"m")?.1;
            return z.sign_once(y.ask_plain(b.0, &q[1])?, gid, 3, b"", b"m").map(drop);
        }
        let q = listed.bind();
        let (a, b) = (x.bind(a.0, &q[0])?, y.bind(b.0, &q[1])?);
        let q = listed.bound(&g, &[a.1, b.1])?.sign(&g, b"", b"m").map_err(|e| e.abort)?.1;
        return z.sign_once(y.ask(b.0, &q[1])?, gid, 3, b"", b"m").map(drop);
    }
    let (mut s, q) = Session::begin(&g, 3, &[h1, h2], &SALTS)?;
    let (a, b) = (x.commit(o1, &q[0], &[3; 48])?, y.commit(o2, &q[1], &[4; 48])?);
    s.committed(&g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    if !pair {
        return z.reveal(y.read_reveal(b.0, &q[1])?, gid, 3, b"", b"m").map(drop);
    }
    let early = x.reveal(x.read_reveal(a.0, &q[0])?, own, 3, b"", b"m")?.1;
    let (q, other) = y.read_pair(b.0, &s.pair_request(&g, 1, &q[1], &early)?)?;
    match g.row().form() {
        Form::Masked => z.reveal_and_sign(q, gid, 3, b"", b"m", &other).map(drop),
        _ => z.reveal_and_flag(q, gid, 3, b"", b"m", &other).map(drop),
    }
}

fn shaped(
    g: &rime::Group,
    x: &ShapedSigner,
    y: &ShapedSigner,
    z: &ShapedSigner,
    gid: &Digest,
    set: u16,
    pair: bool,
) -> Result<(), Abort> {
    let ((o1, h1), (o2, h2)) = (x.offer(&[1; 48]), y.offer(&[2; 48]));
    let (mut s, q) = Session::begin(g, 3, &[h1, h2], &SALTS)?;
    let (a, b) = (x.commit(o1, &q[0], &[3; 48])?, y.commit(o2, &q[1], &[4; 48])?);
    s.committed(g, &[a.2, b.2])?;
    let q = s.reveal(b"", b"m")?;
    if !pair {
        return z.reveal(y.read_reveal(b.0, &q[1])?, gid, set, b"", b"m").map(drop);
    }
    let early = x.reveal(x.read_reveal(a.0, &q[0])?, g.gid(), 3, b"", b"m")?.1;
    let (q, other) = y.read_pair(b.0, &s.pair_request(g, 1, &q[1], &early)?)?;
    match g.row().form() {
        Form::Masked => z.reveal_and_sign(q, gid, set, b"", b"m", &other).map(drop),
        _ => z.reveal_and_flag(q, gid, set, b"", b"m", &other).map(drop),
    }
}

#[test]
fn shaped_calls_refuse_an_approval_for_another_set() {
    for suite in [Suite::Shaped65, Suite::ShapedFlags65] {
        let (data, p) = common::keygen(&mut Meter::new(3), suite, true, 2, 3, Seeds::Fixed("set")).unwrap();
        let g = rime::group(&p[0].description, &data).unwrap();
        let (x, y) = (p[0].shaped.as_ref().unwrap(), p[1].shaped.as_ref().unwrap());
        for pair in [false, true] {
            let ends = [3, 6].map(|set| shaped(&g, x, y, y, g.gid(), set, pair));
            assert_eq!(ends, [Ok(()), Err(Abort::Refused)]);
        }
    }
}

#[test]
fn an_approval_for_another_key_on_the_description_is_refused_in_each_form() {
    use Suite::*;
    for suite in [Masked65, Flags65, Open65, Clear65, Stamped87, Plain87, Shaped65, ShapedFlags65] {
        let options =
            Options { bound: matches!(suite, Shaped65 | ShapedFlags65), wanted: false, attempts: 0 };
        let run = |from: u64| {
            let one =
                |k| common::keygen_run(&mut Meter::new(2), suite, options, 2, 2, Seeds::Fixed("gid"), k);
            (from..from + 20).find_map(|k| one(k).ok()).unwrap()
        };
        let ((data, parties), (second, strangers)) = (run(0), run(20));
        let gid = |data| *rime::group(&parties[0].description, data).unwrap().gid();
        let (own, other) = (gid(&data), gid(&second));
        let (mut head, mut tail) = (own, own);
        head[0] ^= 1;
        tail[63] ^= 128;
        for pair in [false, true] {
            assert_eq!(approve(&data, &parties, &parties[1], &own, pair), Ok(()), "the twin, {suite:?}");
            // Another name at the own signer, and either name at the same place of the other key.
            let (home, away) = (&parties[1], &strangers[1]);
            for (by, gid) in [(home, other), (home, head), (home, tail), (away, own), (away, other)] {
                assert_eq!(approve(&data, &parties, by, &gid, pair), Err(Abort::Refused), "{suite:?}");
            }
        }
    }
}
