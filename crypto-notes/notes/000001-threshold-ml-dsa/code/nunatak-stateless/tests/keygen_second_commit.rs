//! Key generation under a coordinator that sends a second Commit with another o1 after the check and the
//! opening of the cubes. The design (proofs/stateless-keygen.md, section 2, steps 8 to 10, and Theorem 1, proof step 3)
//! says that nothing the adversary does after the list moves the key, and that kd reads the last view.
mod common;

use common::Ends;
use common::{first_coordinator, keygen_parties, last_step};
use harness::seed::Seeds;
use mldsa::ring::{add, centre, mul};
use nunatak_stateless::engine::interpolate;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::key;
use nunatak_stateless::keygen::seeds::Purpose;
use nunatak_stateless::keygen::wire::{Delivery, Reply, Request};
use nunatak_stateless::keys::{Keys, PIECE_LEN};

/// Each party's requests and replies, in order.
struct Log {
    req: Vec<Vec<Request>>,
    rep: Vec<Vec<Option<Reply>>>,
}

/// An honest run with a coordinator that keeps what each party was asked and answered.
fn recorded(purpose: &Purpose, parties: &mut [Party]) -> (Vec<Vec<u8>>, Log) {
    let mut c = first_coordinator(purpose);
    let mut stored = vec![Vec::new(); 4];
    let mut log = Log { req: vec![Vec::new(); 4], rep: vec![Vec::new(); 4] };
    for _ in 0..400 {
        match c.status() {
            Status::Going => {
                let requests = c.requests();
                let mut replies = Vec::new();
                for (p, bytes) in &requests {
                    log.req[*p].push(last_step(bytes).expect("a request"));
                    let r = parties[*p].answer(bytes);
                    log.rep[*p]
                        .push(r.as_ref().ok().map(|b| Reply::decode_named(b).map(|x| x.1).expect("a reply")));
                    replies.push((*p, r));
                }
                for (p, r) in replies {
                    c.take(p, r);
                }
            }
            Status::Deliver => {
                for (p, bytes) in c.deliveries() {
                    let r = parties[p].end(&bytes);
                    if let Ok(b) = &r {
                        stored[p] = b.to_vec();
                    }
                    c.delivered(p, &common::names(&parties[p], &bytes), r.map(|_| ()));
                }
            }
            Status::Done | Status::Failed => break,
        }
    }
    assert!(c.status() == Status::Done, "the honest run ends");
    (stored, log)
}

/// The key that the pieces sum to, centred, and kd.
fn key_of(stored: &[Vec<u8>]) -> (Vec<i32>, [u8; 64], Vec<u8>) {
    let keys: Vec<Keys> = stored.iter().map(|b| Keys::decode(b).expect("keys")).collect();
    let mut s = Vec::new();
    for c in 0..PIECE_LEN {
        let mut sum = 0;
        for j in 0..4 {
            sum = add(sum, keys[(j + 1) % 4].pieces[j][c]);
        }
        s.push(centre(sum));
    }
    (s, keys[0].kd, keys[0].pk.clone())
}

fn last(log: &Log, p: usize, f: impl Fn(&Request) -> bool) -> (usize, &Request) {
    let k = log.req[p].iter().rposition(f).expect("a request of that kind");
    (k, &log.req[p][k])
}

/// What the replay gave: whether each step was refused, and else the new stored keys.
enum Outcome {
    Refused(&'static str, usize),
    Stored(Vec<Vec<u8>>),
}

/// After the honest run, the coordinator asks every party again to commit, with o1 changed by delta at one place,
/// then replays its Key request, collects the new vectors of t and their MACs, asks for Final, and delivers.
fn replay(parties: &mut [Party], log: &Log, place: usize, delta: u32) -> Outcome {
    for p in 0..4 {
        let (_, r) = last(log, p, |r| matches!(r, Request::Commit { .. }));
        let Request::Commit { certificate, opened, windows } = r.clone() else { unreachable!() };
        let mut o1 = opened;
        o1[place] = add(o1[place], delta);
        let again = Request::Commit { certificate, opened: o1, windows };
        if parties[p].answer(&again.encode()).is_err() {
            return Outcome::Refused("commit", p);
        }
    }
    let mut t = Vec::new();
    for p in 0..4 {
        let (_, r) = last(log, p, |r| matches!(r, Request::Key { .. }));
        match parties[p].answer(&r.encode()).map(|b| Reply::decode_named(&b).map(|x| x.1).expect("a reply")) {
            Ok(Reply::Vector { values, tags }) => t.push((values, tags)),
            _ => return Outcome::Refused("key", p),
        }
    }
    let mut finals = Vec::new();
    let mut given = Vec::new();
    for p in 0..4 {
        let b = (p + 1) % 4;
        let mut tags = [[0u8; 32]; 4];
        for i in 0..4 {
            if i != p {
                tags[i] = t[i].1[p];
            }
        }
        let req = Request::Final { vector: (b, t[b].0.clone()), tags };
        match parties[p].answer(&req.encode()).map(|b| Reply::decode_named(&b).map(|x| x.1).expect("a reply"))
        {
            Ok(Reply::Final { sig, given: g }) => {
                finals.push((p, sig));
                given.extend(g);
            }
            _ => return Outcome::Refused("final", p),
        }
    }
    let mut stored = Vec::new();
    for p in 0..4 {
        let mine = given.iter().filter(|g| g.to == p).cloned().collect();
        let d = Delivery { finals: finals.clone(), given: mine, last: true };
        match parties[p].end(&d.encode()) {
            Ok(b) => stored.push(b.to_vec()),
            Err(_) => return Outcome::Refused("finish", p),
        }
    }
    Outcome::Stored(stored)
}

/// The opened cubes, from two parties' vectors of step 9, and a coefficient c of s1 at its largest value 4, with the
/// place of its first trit and the change of o1 there that adds 1 to it.
fn shift_one(log: &Log, s: &[i32]) -> (usize, usize, u32) {
    let mut vectors = Vec::new();
    for p in 0..2 {
        let (k, _) = last(log, p, |r| matches!(r, Request::Cubes { .. }));
        match &log.rep[p][k] {
            Some(Reply::Vector { values, .. }) => vectors.push(values.clone()),
            _ => panic!("party {p} opened its cubes"),
        }
    }
    let opened = interpolate(&[0, 1], &[&vectors[0], &vectors[1]], 0);
    let f = key::factors(&opened[..key::VALUES]).expect("factors");
    let c = (0..1280).find(|&c| s[c] == 4).expect("a coefficient of s1 at 4");
    let delta = key::inverse(mul(3, f.beta[c]));
    (c, f.places[c], delta)
}

#[test]
fn a_second_commit_after_the_check_moves_no_key() {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("second commit"));
    let (stored, log) = recorded(&purpose, &mut parties);
    let (s, kd, pk) = key_of(&stored);
    let (c, place, delta) = shift_one(&log, &s);
    match replay(&mut parties, &log, place, delta) {
        Outcome::Refused(step, p) => {
            assert_eq!((step, p), ("key", 0), "the commit is taken, and drops the view")
        }
        Outcome::Stored(again) => {
            let (s2, kd2, pk2) = key_of(&again);
            let moved: Vec<usize> = (0..PIECE_LEN).filter(|&i| s2[i] != s[i]).collect();
            println!(
                "coefficient {c}: {} before, {} after; moved {:?}; kd same {}; pk same {}",
                s[c],
                s2[c],
                moved,
                kd == kd2,
                pk == pk2
            );
            assert!(
                kd2 == kd && pk2 == pk && moved.is_empty(),
                "a second key for the purpose: coefficient {c} is now {}",
                s2[c]
            );
        }
    }
}

/// The honest twin: the same replay with o1 unchanged gives back the same key, so a change comes from o1 alone.
#[test]
fn the_same_replay_with_the_same_o1_gives_the_same_key() {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("second commit"));
    let (stored, log) = recorded(&purpose, &mut parties);
    let (s, kd, pk) = key_of(&stored);
    let (_, place, _) = shift_one(&log, &s);
    match replay(&mut parties, &log, place, 0) {
        Outcome::Refused(step, p) => panic!("party {p} refused an unchanged replay at {step}"),
        Outcome::Stored(again) => {
            let (s2, kd2, pk2) = key_of(&again);
            assert!(s2 == s && kd2 == kd && pk2 == pk);
        }
    }
}

/// The second form: the coordinator asks again to commit with another o1 after t has opened, then replays its Final
/// request. The aim is stored pieces from the new o1 under the same kd and public key.
fn replay_final(parties: &mut [Party], log: &Log, place: usize, delta: u32) -> Outcome {
    for p in 0..4 {
        let (_, r) = last(log, p, |r| matches!(r, Request::Commit { .. }));
        let Request::Commit { certificate, opened, windows } = r.clone() else { unreachable!() };
        let mut o1 = opened;
        o1[place] = add(o1[place], delta);
        if parties[p].answer(&Request::Commit { certificate, opened: o1, windows }.encode()).is_err() {
            return Outcome::Refused("commit", p);
        }
    }
    let mut finals = Vec::new();
    let mut given = Vec::new();
    for p in 0..4 {
        let (_, r) = last(log, p, |r| matches!(r, Request::Final { .. }));
        match parties[p].answer(&r.encode()).map(|b| Reply::decode_named(&b).map(|x| x.1).expect("a reply")) {
            Ok(Reply::Final { sig, given: g }) => {
                finals.push((p, sig));
                given.extend(g);
            }
            _ => return Outcome::Refused("final", p),
        }
    }
    let mut stored = Vec::new();
    for p in 0..4 {
        let mine = given.iter().filter(|g| g.to == p).cloned().collect();
        match parties[p].end(&Delivery { finals: finals.clone(), given: mine, last: true }.encode()) {
            Ok(b) => stored.push(b.to_vec()),
            Err(_) => return Outcome::Refused("finish", p),
        }
    }
    Outcome::Stored(stored)
}

#[test]
fn a_second_commit_after_t_opened_leaves_the_stored_pieces_on_the_key() {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("second commit"));
    let (stored, log) = recorded(&purpose, &mut parties);
    let (s, kd, pk) = key_of(&stored);
    let (c, place, delta) = shift_one(&log, &s);
    match replay_final(&mut parties, &log, place, delta) {
        Outcome::Refused(step, p) => assert_eq!((step, p), ("final", 0)),
        Outcome::Stored(again) => {
            let (s2, kd2, pk2) = key_of(&again);
            println!(
                "coefficient {c}: {} before, {} after; kd same {}; pk same {}",
                s[c],
                s2[c],
                kd == kd2,
                pk == pk2
            );
            assert!(s2 == s, "stored pieces sum to another key under the same kd and public key");
        }
    }
}

/// The twin: with o1 unchanged, the same replay ends on the same keys.
#[test]
fn the_same_commit_after_t_opened_gives_the_same_stored_keys() {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("second commit"));
    let (stored, log) = recorded(&purpose, &mut parties);
    match replay_final(&mut parties, &log, 0, 0) {
        Outcome::Refused(step, p) => panic!("party {p} refused an unchanged replay at {step}"),
        Outcome::Stored(again) => assert!(again == stored),
    }
}

/// The honest run up to the replies that open t, with no Final request sent yet.
fn recorded_until_final(purpose: &Purpose, parties: &mut [Party]) -> Log {
    let mut c = first_coordinator(purpose);
    let mut log = Log { req: vec![Vec::new(); 4], rep: vec![Vec::new(); 4] };
    for _ in 0..40 {
        let requests = c.requests();
        if requests.iter().any(|(_, b)| matches!(last_step(b), Some(Request::Final { .. }))) {
            return log;
        }
        let mut replies = Vec::new();
        for (p, bytes) in &requests {
            log.req[*p].push(last_step(bytes).expect("a request"));
            let r = parties[*p].answer(bytes);
            log.rep[*p].push(r.as_ref().ok().map(|b| Reply::decode_named(b).map(|x| x.1).expect("a reply")));
            replies.push((*p, r));
        }
        for (p, r) in replies {
            c.take(p, r);
        }
    }
    panic!("no Final request");
}

/// The value at 0 of the vectors that parties 0 and 1 sent in reply to their last request of a kind.
fn opened_by(log: &Log, f: impl Fn(&Request) -> bool) -> Vec<u32> {
    let mut vectors = Vec::new();
    for p in 0..2 {
        let (k, _) = last(log, p, &f);
        match &log.rep[p][k] {
            Some(Reply::Vector { values, .. }) => vectors.push(values.clone()),
            _ => panic!("party {p} sent a vector"),
        }
    }
    interpolate(&[0, 1], &[&vectors[0], &vectors[1]], 0)
}

/// The replay of Commit, Key, Final and the delivery with o1 changed by a whole vector.
fn replay_all(parties: &mut [Party], log: &mut Log, delta: &[u32]) -> Outcome {
    for p in 0..4 {
        let (k, r) = last(log, p, |r| matches!(r, Request::Commit { .. }));
        let Request::Commit { certificate, opened, windows } = r.clone() else { unreachable!() };
        let mut o1 = opened;
        for i in 0..o1.len() {
            o1[i] = add(o1[i], delta[i]);
        }
        log.req[p][k] = Request::Commit { certificate, opened: o1, windows };
    }
    replay(parties, log, 0, 0)
}

/// Whether the coordinator, with four honest parties and from public values alone, ends the purpose's one run on a
/// public key whose secret it chose: (whether the parties stored keys, whether the coordinator's stock signature
/// verifies under their stored public key).
fn own_key(shift: bool) -> (bool, bool) {
    use mldsa::encode::{SecretParts, pk_decode, sk_encode};
    use mldsa::ring::{from_signed, sub};
    use mldsa::{MAX_K, MAX_L, Set};
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("own key"));
    let mut log = recorded_until_final(&purpose, &mut parties);
    let cubes = opened_by(&log, |r| matches!(r, Request::Cubes { .. }));
    let t = opened_by(&log, |r| matches!(r, Request::Key { .. }));
    let f = key::factors(&cubes[..key::VALUES]).expect("factors");
    let rho = key::rho_of(&cubes[key::VALUES..]);
    // The coordinator's own short secret, and t* = A s1* + s2* under the opened rho.
    let mut x = 12345u64;
    let mut mine = Vec::new();
    for _ in 0..PIECE_LEN {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        mine.push(from_signed(((x >> 33) % 9) as i32 - 4));
    }
    let target = key::t_of(&rho, &mine).expect("A");
    // Coefficient c of s2 moves by 3 beta delta at the place of its first trit, and t moves with it.
    let mut delta = vec![0u32; key::VALUES];
    if shift {
        for i in 0..t.len() {
            let c = 1280 + i;
            delta[f.places[c]] = mul(sub(target[i], t[i]), key::inverse(mul(3, f.beta[c])));
        }
    }
    let stored = match replay_all(&mut parties, &mut log, &delta) {
        Outcome::Refused(step, p) => {
            println!("party {p} refused at {step}");
            return (false, false);
        }
        Outcome::Stored(s) => s,
    };
    let keys: Vec<Keys> = stored.iter().map(|b| Keys::decode(b).expect("keys")).collect();
    for i in 0..4 {
        assert!(keys[i].pk == keys[0].pk && keys[i].kd == keys[0].kd);
    }
    let set = Set::MlDsa65;
    let mut parts = SecretParts {
        rho: [0; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(&keys[0].pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    let mut t1 = [[0; 256]; MAX_K];
    parts.rho = pk_decode(set, &keys[0].pk, &mut t1);
    for c in 0..PIECE_LEN {
        if c < 1280 {
            parts.s1[c / 256][c % 256] = mine[c]
        } else {
            parts.s2[(c - 1280) / 256][c % 256] = mine[c]
        }
    }
    for i in 0..1536 {
        parts.t0[i / 256][i % 256] = from_signed(keys[0].t0[i]);
    }
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    let mut sig = vec![0; set.sig_len()];
    let made = mldsa::sign(set, &sk, b"", b"signed by the coordinator alone", &[1; 32], &mut sig);
    let good = made && mldsa::verify(set, &keys[0].pk, b"", b"signed by the coordinator alone", &sig);
    if good {
        harness::stock::assert_verifies(&keys[0].pk, b"", b"signed by the coordinator alone", &sig);
    }
    (true, good)
}

#[test]
fn a_second_commit_puts_no_key_of_the_coordinator_in_place() {
    assert!(
        !own_key(true).1,
        "four honest parties hold a public key whose secret the coordinator chose, and its stock signature verifies"
    );
}

/// The twin: with o1 unchanged the parties end with their own key, under which the coordinator's secret signs nothing.
#[test]
fn with_the_same_o1_the_coordinators_secret_signs_nothing() {
    assert_eq!(own_key(false), (true, false));
}
