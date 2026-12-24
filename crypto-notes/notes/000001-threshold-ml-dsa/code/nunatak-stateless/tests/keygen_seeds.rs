//! Part A of key generation: plays against the rules that guard contributions and pair keys, and against progress.
//! Each test states a property that the design promises, beside a twin, and two controls show that the attacks give
//! the key once they are handed what the rules hide.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::Ends;
use common::{first_coordinator, last_step, named};
use harness::seed::Seeds;
use mldsa::encode::{SecretParts, pk_decode, sk_encode};
use mldsa::ring::{add, centre, from_signed, mul, sub};
use mldsa::{MAX_K, MAX_L, Set};
use nunatak_stateless::engine::{interpolate, point};
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::key::{self, COEFFS, VALUES};
use nunatak_stateless::keygen::seeds::{self, Bytes, Dealing, Hello, Listed, Opened, Purpose};
use nunatak_stateless::keygen::wire::{self, Given, Reply, Request};
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::{Lie, Step};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::{Key, RULES, View};
use nunatak_stateless::params::Q;
use nunatak_stateless::{Abort, ext, pieces, tags};

struct Setup {
    purpose: Purpose,
    pi: View,
    sk: Vec<Vec<u8>>,
    sigma: Vec<[u8; 64]>,
    parties: Vec<Party>,
}

fn setup(name: &'static str) -> Setup {
    let s = Seeds::Fixed(name);
    let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut sk = Vec::new();
    for i in 0..4 {
        let (p, k) = ext::identity(&s.get("identity", i, 0));
        identities[i] = p;
        sk.push(k.to_vec());
    }
    let purpose = Purpose { task: b"seeds and pair keys".to_vec(), identities, rules: RULES };
    let pi = purpose.digest();
    let (mut sigma, mut parties) = (Vec::new(), Vec::new());
    for i in 0..4 {
        let fresh = s.get("purpose", i, 0);
        sigma.push(seeds::purpose_seed(&sk[i], &pi, 0, &fresh));
        parties.push(named(Party::new(i, &purpose, &sk[i], &fresh).unwrap()));
    }
    Setup { purpose, pi, sk, sigma, parties }
}

/// What passes on the network in a run with the honest coordinator.
struct Log {
    pairs: Vec<(usize, Request, Option<Reply>)>,
    stored: Vec<Option<Vec<u8>>>,
    done: bool,
    named: [bool; 4],
    rounds: usize,
}

/// A change to the reply of a party, given the step that it was asked for.
type Hook<'a> = &'a mut dyn FnMut(usize, &Request, Option<Reply>) -> Option<Reply>;

/// Runs the honest coordinator; hook may replace the reply of a corrupt party.
fn drive(s: &mut Setup, hook: Hook) -> Log {
    let mut c = first_coordinator(&s.purpose);
    let log = Log { pairs: Vec::new(), stored: vec![None; 4], done: false, named: [false; 4], rounds: 0 };
    go(s, &mut c, log, hook)
}

/// Goes on with a coordinator until it ends.
fn go(s: &mut Setup, c: &mut Coordinator, mut log: Log, hook: Hook) -> Log {
    for _ in 0..400 {
        match c.status() {
            Status::Going => {
                let requests = c.requests();
                log.rounds += 1;
                for (j, bytes) in requests {
                    let req = last_step(&bytes);
                    let reply = s.parties[j]
                        .answer(&bytes)
                        .ok()
                        .map(|b| Reply::decode_named(&b).map(|x| x.1).unwrap());
                    let reply = match &req {
                        Some(r) => hook(j, r, reply),
                        // A cheater answers a request that an honest party would refuse as malformed.
                        None if common::kind(&bytes) == 2 => {
                            let r = Request::List {
                                list: Vec::new(),
                                deals: Vec::new(),
                                forwards: Vec::new(),
                                windows: Vec::new(),
                            };
                            hook(j, &r, reply)
                        }
                        None => reply,
                    };
                    let answers = wire::answers(&s.pi, j, &bytes);
                    c.take(j, reply.as_ref().map(|r| r.named(&answers)).ok_or(Abort::Link));
                    if let Some(r) = req {
                        log.pairs.push((j, r, reply));
                    }
                }
            }
            Status::Deliver => {
                for (j, bytes) in c.deliveries() {
                    let named = wire::answers(&s.pi, j, &bytes);
                    match s.parties[j].end(&bytes) {
                        Ok(b) => {
                            log.stored[j] = Some(b.to_vec());
                            c.delivered(j, &named, Ok(()));
                        }
                        Err(e) => c.delivered(j, &named, Err(e)),
                    }
                }
            }
            _ => break,
        }
    }
    log.done = c.status() == Status::Done;
    log.named = c.named();
    log
}

fn honest(_: usize, _: &Request, r: Option<Reply>) -> Option<Reply> {
    r
}

fn ask(p: &mut Party, r: &Request) -> Option<Reply> {
    p.answer(&r.encode()).ok().map(|b| Reply::decode_named(&b).map(|x| x.1).unwrap())
}

/// Values that anyone on the network reads.
struct Public {
    hellos: Vec<Option<Hello>>,
    deals: Vec<Option<Dealing>>,
    list: Listed,
    kd0: View,
    v0: View,
    v2: View,
    kd: View,
    o1: Vec<u32>,
    cubes: Vec<Option<Vec<u32>>>,
    o3: Vec<u32>,
    t: Vec<u32>,
    rho: [u8; 32],
}

fn line(v: &[Option<Vec<u32>>]) -> Vec<u32> {
    let have: Vec<usize> = (0..3).filter(|&i| v[i].is_some()).collect();
    let (a, b) = (have[0], have[1]);
    interpolate(&[a, b], &[v[a].as_ref().unwrap(), v[b].as_ref().unwrap()], 0)
}

fn public(s: &Setup, log: &Log) -> Public {
    let (mut hellos, mut deals, mut cubes, mut tees) =
        (vec![None; 4], vec![None; 4], vec![None; 4], vec![None; 4]);
    let (mut list, mut o1, mut o2) = (Vec::new(), Vec::new(), Vec::new());
    for (j, req, rep) in &log.pairs {
        match (req, rep) {
            (_, Some(Reply::Hello(h))) => hellos[*j] = Some(h.clone()),
            (_, Some(Reply::Deal(d))) => deals[*j] = Some(d.clone()),
            (Request::List { list: l, .. }, _) => list = l.clone(),
            (Request::Commit { opened, .. }, _) => o1 = opened.clone(),
            (Request::Prove { opened, .. }, _) => o2 = opened.clone(),
            (Request::Cubes { .. }, Some(Reply::Vector { values, .. })) => cubes[*j] = Some(values.clone()),
            (Request::Key { .. }, Some(Reply::Vector { values, .. })) => tees[*j] = Some(values.clone()),
            _ => {}
        }
    }
    let kd0 = seeds::first_digest(&s.pi, &seeds::list_digest(&s.pi, &list));
    let v0 = key::first_view(&kd0, 0);
    let v2 = key::next_view(&key::next_view(&v0, &o1), &o2);
    let o3 = line(&cubes);
    let t = line(&tees);
    let kd = key::final_digest(&kd0, &key::next_view(&key::next_view(&v2, &o3), &t));
    let rho = key::rho_of(&o3[VALUES..]);
    Public { hellos, deals, list, kd0, v0, v2, kd, o1, cubes, o3, t, rho }
}

/// Whether s is the secret key of the run, by public values alone; if so, forges a stock signature under pk.
fn is_the_key(p: &Public, pk: &[u8], s: &[u32]) -> bool {
    let short = s.iter().all(|&x| (-4..=4).contains(&centre(x)));
    if !short || key::t_of(&p.rho, s).unwrap() != p.t {
        return false;
    }
    let set = Set::MlDsa65;
    let mut parts = SecretParts {
        rho: [0; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    let mut t1 = [[0; 256]; MAX_K];
    parts.rho = pk_decode(set, pk, &mut t1);
    for c in 0..COEFFS {
        if c < 1280 { parts.s1[c / 256][c % 256] = s[c] } else { parts.s2[(c - 1280) / 256][c % 256] = s[c] }
    }
    for i in 0..1536 {
        let r = (p.t[i] % 8192) as i32;
        parts.t0[i / 256][i % 256] = from_signed(if r > 4096 { r - 8192 } else { r });
    }
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    let mut sig = vec![0; set.sig_len()];
    assert!(mldsa::sign(set, &sk, b"", b"forged", &[1; 32], &mut sig));
    harness::stock::assert_verifies(pk, b"", b"forged", &sig);
    true
}

/// Solves m x = r mod q for a square m.
fn solve(mut m: Vec<Vec<u32>>, mut r: Vec<u32>) -> Option<Vec<u32>> {
    let n = r.len();
    let q = Q as u64;
    for c in 0..n {
        let p = (c..n).find(|&i| m[i][c] != 0)?;
        m.swap(c, p);
        r.swap(c, p);
        let inv = key::inverse(m[c][c]);
        for x in c..n {
            m[c][x] = mul(m[c][x], inv);
        }
        r[c] = mul(r[c], inv);
        let row = m[c].clone();
        for i in c + 1..n {
            let f = m[i][c] as u64;
            if f != 0 {
                let g = q - f;
                for x in c..n {
                    m[i][x] = ((m[i][x] as u64 + g * row[x] as u64) % q) as u32;
                }
                r[i] = ((r[i] as u64 + g * r[c] as u64) % q) as u32;
            }
        }
    }
    for c in (0..n).rev() {
        for i in 0..c {
            r[i] = sub(r[i], mul(m[i][c], r[c]));
        }
    }
    Some(r)
}

fn sum_with(k: &Keys, piece: &[u32]) -> Vec<u32> {
    let mut s = piece.to_vec();
    for j in 0..4 {
        if j != k.me {
            for c in 0..COEFFS {
                s[c] = add(s[c], k.pieces[j][c]);
            }
        }
    }
    s
}

/// A hello of party from at a draw number with these keys, under its own valid signature.
fn hello_with(s: &Setup, from: usize, draw: u8, keys: [Vec<u8>; 4]) -> Hello {
    let mut body = vec![draw];
    for i in 0..4 {
        if i != from {
            body.extend_from_slice(&keys[i]);
        }
    }
    let sig = seeds::sign(&s.sk[from], &s.purpose.identities, &s.pi, from, b"hello", &body).unwrap();
    Hello { from, draw, keys, sig }
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn key32(b: &[u8]) -> Key {
    let mut k = [0; 32];
    k.copy_from_slice(b);
    k
}

/// The key from the contributions of dealers 0 and 1 to set 3, beside party 3's own pieces.
fn key_from_set_three(s: &Setup, p: &Public, log: &Log, b0: Key, b1: Key) -> bool {
    if seeds::entry(&s.pi, 0, 3, &b0) != p.list[0].table[3]
        || seeds::entry(&s.pi, 1, 3, &b1) != p.list[1].table[3]
    {
        return false;
    }
    let mut bytes = Bytes::default();
    bytes.b[0][3] = b0;
    bytes.b[1][3] = b1;
    let all = seeds::set_seeds(&p.kd0, &p.list, 0, &bytes);
    let f = key::factors(&p.o3[..VALUES]).unwrap();
    let piece = key::pieces(&all, 0, &p.v0, &p.o1, &f)[3].clone();
    let mine = Keys::decode(log.stored[3].as_ref().unwrap()).unwrap();
    is_the_key(p, &mine.pk, &sum_with(&mine, &piece))
}

/// Party 3 is corrupt and reads the network. After an honest run it signs a second hello, whose keys for dealers 0
/// and 1 are copied from party 2's hello if copy is set, and shows it to each dealer once.
fn second_hello_to_dealers(copy: bool) -> bool {
    let mut s = setup("copied key");
    let log = drive(&mut s, &mut honest);
    assert!(log.done);
    let p = public(&s, &log);
    assert_eq!((p.list[0].from, p.list[1].from), (0, 1));
    let mut keys = Hello::make(3, 1, &s.sigma[3], &s.sk[3], &s.purpose.identities, &s.pi).unwrap().keys;
    if copy {
        keys[0] = p.hellos[2].as_ref().unwrap().keys[0].clone();
        keys[1] = p.hellos[2].as_ref().unwrap().keys[1].clone();
    }
    let forged = hello_with(&s, 3, 1, keys);
    let mut b = Vec::new();
    for i in 0..2 {
        let d = p.deals[i].as_ref().unwrap();
        let mine = match seeds::open_deal(
            3,
            0,
            &s.sigma[3],
            &s.pi,
            &s.purpose.identities,
            &d.header,
            &d.items[d.item_for(3).unwrap()],
        ) {
            Opened::Good(x) => x,
            _ => panic!("party 3's own item"),
        };
        let again = match ask(&mut s.parties[i], &Request::Hellos(vec![forged.clone()])) {
            Some(Reply::Deal(x)) if x.item_for(3).is_some() => x,
            _ => return false,
        };
        let pad = xor(&again.items[again.item_for(3).unwrap()].masked, &mine);
        let theirs = xor(&d.items[d.item_for(2).unwrap()].masked, &pad);
        // The item to party 2 holds the sets other than the dealer and 2, in order: set 3 is second.
        b.push(key32(&theirs[32..64]));
    }
    key_from_set_three(&s, &p, &log, b[0], b[1])
}

#[test]
fn a_copied_kem_key_in_a_hello_opens_no_dealt_byte() {
    assert!(!second_hello_to_dealers(true), "one corrupt party holds the key and forged a stock signature");
}

#[test]
fn twin_a_second_hello_with_own_keys_opens_no_dealt_byte() {
    assert!(!second_hello_to_dealers(false));
}

#[test]
fn control_the_true_contributions_to_set_three_give_the_key() {
    let mut s = setup("copied key");
    let log = drive(&mut s, &mut honest);
    let p = public(&s, &log);
    let b = [0, 1].map(|i| seeds::contribution(&s.sigma[i], 3));
    assert!(key_from_set_three(&s, &p, &log, b[0], b[1]));
}

/// The same through forwards: one honest holder, party 0, is asked to forward to party 2 and to the second hello.
fn second_hello_to_a_holder(copy: bool) -> bool {
    let mut s = setup("copied key forward");
    let log = drive(&mut s, &mut honest);
    assert!(log.done);
    let p = public(&s, &log);
    let mut keys = Hello::make(3, 1, &s.sigma[3], &s.sk[3], &s.purpose.identities, &s.pi).unwrap().keys;
    if copy {
        keys[0] = p.hellos[2].as_ref().unwrap().keys[0].clone();
    }
    let forged = hello_with(&s, 3, 1, keys);
    let mut items = Vec::new();
    for h in [p.hellos[2].clone().unwrap(), forged, p.hellos[3].clone().unwrap()] {
        match ask(&mut s.parties[0], &Request::Forward { list: p.list.clone(), hello: h }) {
            Some(Reply::Forward(f)) => items.push(f),
            _ => return false,
        }
    }
    let mine = match seeds::open_forward(3, 0, &s.sigma[3], &s.pi, &s.purpose.identities, &p.list, &items[2])
    {
        Opened::Good(x) => x,
        _ => panic!("party 3's own forward"),
    };
    let theirs = xor(&items[0].item.masked, &xor(&items[1].item.masked, &mine));
    assert_eq!(seeds::shared(&p.list, 0, 2), vec![(0, 1), (0, 3), (1, 3)]);
    key_from_set_three(&s, &p, &log, key32(&theirs[32..64]), key32(&theirs[64..96]))
}

#[test]
fn a_copied_kem_key_in_a_hello_opens_no_forwarded_byte() {
    assert!(!second_hello_to_a_holder(true), "one corrupt party holds the key and forged a stock signature");
}

#[test]
fn twin_a_second_hello_with_own_keys_opens_no_forwarded_byte() {
    assert!(!second_hello_to_a_holder(false));
}

/// Party 3, the verifier W, reads key tags for W given to party 2 under the all-zero pair key, and solves them for
/// piece 3 with the seed k_2 that it holds by right.
fn key_from_tags(p: &Public, log: &Log, given: &[Given]) -> bool {
    key_from_tags_under(&[[0; 32]; 4], p, log, given)
}

/// The same under a key for each giver.
fn key_from_tags_under(pair: &[Key; 4], p: &Public, log: &Log, given: &[Given]) -> bool {
    let mine = Keys::decode(log.stored[3].as_ref().unwrap()).unwrap();
    assert_eq!(mine.kd, p.kd);
    for g in given {
        if g.to == 2 && g.about == 3 && g.full {
            let Some(body) = key::open_given(&pair[g.from], &p.kd, 2, g) else { continue };
            let u = key::read_key_tags(&body).unwrap();
            let (chi, masks) = tags::lasting(&mine.seeds[2], &p.kd, RULES, 3);
            let mut piece = Vec::new();
            for poly in 0..11 {
                let mut row = vec![0u32; 256];
                for i in 0..256 {
                    let mut e = vec![0u32; 256];
                    e[i] = 1;
                    row[i] = tags::poly_tag(&chi, poly, &e)[0];
                }
                let (mut m, mut r) = (Vec::new(), Vec::new());
                for k in 0..256 {
                    m.push(
                        (0..256)
                            .map(|j| if j + k < 256 { row[j + k] } else { sub(0, row[j + k - 256]) })
                            .collect(),
                    );
                    r.push(sub(u[256 * poly + k][0], masks[256 * poly + k][0]));
                }
                let f = key::inverse(if poly < 5 { 8 } else { Q - 16 });
                piece.extend(solve(m, r).unwrap().iter().map(|&y| mul(y, f)));
            }
            return is_the_key(p, &mine.pk, &sum_with(&mine, &piece));
        }
    }
    false
}

fn given_in(log: &Log) -> Vec<Given> {
    let mut out = Vec::new();
    for (_, _, rep) in &log.pairs {
        match rep {
            Some(Reply::Final { given, .. }) => out.extend(given.iter().cloned()),
            Some(Reply::Given(g)) => out.push(g.clone()),
            _ => {}
        }
    }
    out
}

/// Everyone follows the protocol. Honest party 2 misses the request to deal once; party 3 only listens.
#[cfg(feature = "cheat")]
fn late_dealer(late: bool) -> bool {
    let mut s = setup("late dealer");
    if late {
        s.parties[2].cheat(Lie::Late(Step::Deal));
    }
    let log = drive(&mut s, &mut honest);
    assert!(log.done && log.stored[3].is_some());
    let p = public(&s, &log);
    key_from_tags(&p, &log, &given_in(&log))
}

#[cfg(feature = "cheat")]
#[test]
fn key_tags_for_a_late_honest_party_stay_hidden() {
    assert!(!late_dealer(true), "a listening party holds the key and forged a stock signature");
}

#[cfg(feature = "cheat")]
#[test]
fn twin_key_tags_stay_hidden_when_nobody_is_late() {
    assert!(!late_dealer(false));
}

#[test]
fn control_key_tags_under_the_true_pair_key_give_the_key() {
    let mut s = setup("late dealer");
    let log = drive(&mut s, &mut honest);
    let p = public(&s, &log);
    let pair = *Keys::decode(log.stored[2].as_ref().unwrap()).unwrap().pair;
    assert!(key_from_tags_under(&pair, &p, &log, &given_in(&log)));
}

/// After an honest run a lying coordinator shows party 0 the list again, without party 2's item if drop is set, and
/// then the request of the final signature again.
fn list_again(drop: bool) -> bool {
    let mut s = setup("list again");
    let log = drive(&mut s, &mut honest);
    assert!(log.done);
    let p = public(&s, &log);
    let mut given = Vec::new();
    for (j, req, _) in &log.pairs {
        let mut req = req.clone();
        match &mut req {
            Request::List { deals, .. } if *j == 0 => {
                deals.retain(|d| !drop || d.0.from != 2);
                ask(&mut s.parties[0], &req);
            }
            Request::Final { .. } if *j == 0 => {
                if let Some(Reply::Final { given: g, .. }) = ask(&mut s.parties[0], &req) {
                    given = g;
                }
            }
            _ => {}
        }
    }
    key_from_tags(&p, &log, &given)
}

#[test]
fn a_list_shown_again_without_an_item_opens_no_key_tags() {
    assert!(!list_again(true), "party 3 and the coordinator hold the key and forged a stock signature");
}

#[test]
fn twin_a_list_shown_again_whole_opens_no_key_tags() {
    assert!(!list_again(false));
}

/// No party is corrupt. After an honest run a lying coordinator shows parties 2 and 3 the list again with forwards
/// in place of items (if forwards is set), so that the request gives them no part, and opens to them cubes of its choice under
/// MACs that it makes with the all-zero key. Their points of t then give s2, and t gives s1.
fn coordinator_alone(forwards: bool) -> bool {
    let mut s = setup("coordinator alone");
    let log = drive(&mut s, &mut honest);
    assert!(log.done);
    let p = public(&s, &log);
    assert!(p.o3[..VALUES].iter().all(|&c| c != 0));
    let mut w = p.o3.clone();
    for c in 1280..COEFFS {
        w[c] = mul(w[c], 8);
        w[COEFFS + c] = mul(w[COEFFS + c], 27);
    }
    let mut points = Vec::new();
    for me in [2usize, 3] {
        let mut fwds = Vec::new();
        for h in 0..2 {
            let r = Request::Forward { list: p.list.clone(), hello: p.hellos[me].clone().unwrap() };
            if let Some(Reply::Forward(f)) = ask(&mut s.parties[h], &r) {
                fwds.push(f);
            }
        }
        let mut deals = Vec::new();
        for i in 0..4 {
            let d = p.deals[i].as_ref().unwrap();
            if !forwards && i != me {
                deals.push((d.header.clone(), d.items[d.item_for(me).unwrap()].clone()));
            }
        }
        ask(
            &mut s.parties[me],
            &Request::List { list: p.list.clone(), deals, forwards: fwds, windows: Vec::new() },
        );
        let own = p.cubes[me].as_ref().unwrap();
        let at = |x: u32| -> Vec<u32> {
            let k = mul(x, key::inverse(point(me)));
            (0..own.len()).map(|i| add(w[i], mul(sub(own[i], w[i]), k))).collect()
        };
        let mut t = [[0u8; 32]; 4];
        for i in 0..2 {
            t[i] = key::open_tag(&[0; 32], &p.kd0, key::STEP_CUBES, &p.v2, i, me, &at(point(i)));
        }
        match ask(&mut s.parties[me], &Request::Key { vector: (0, at(point(0))), tags: t }) {
            Some(Reply::Vector { values, .. }) => points.push(values),
            _ => return false,
        }
    }
    let other = interpolate(&[2, 3], &[&points[0], &points[1]], 0);
    let (f, g) = (key::factors(&p.o3[..VALUES]).unwrap(), key::factors(&w[..VALUES]).unwrap());
    let root = |k: usize| key::inverse(mul(f.alpha[k], key::SPREAD));
    let zeta = mul(sub(key::SPREAD, 1), key::inverse(2));
    assert_eq!(mul(zeta, mul(zeta, zeta)), 1);
    let trit = |x: &key::Factors, k: usize, a: u32| add(mul(x.alpha[k], a), mul(x.beta[k], mul(a, a)));
    let mut s2 = Vec::new();
    for c in 1280..COEFFS {
        let d = sub(other[c - 1280], p.t[c - 1280]);
        let mut found = Vec::new();
        let (mut a, e) = (root(c), COEFFS + c);
        for _ in 0..3 {
            let mut b = root(e);
            for _ in 0..3 {
                let old = add(mul(3, trit(&f, c, a)), trit(&f, e, b));
                let new = add(mul(3, trit(&g, c, a)), trit(&g, e, b));
                if sub(new, old) == d {
                    found.push(old);
                }
                b = mul(b, zeta);
            }
            a = mul(a, zeta);
        }
        if found.len() != 1 {
            return false;
        }
        s2.push(found[0]);
    }
    let (a, _) = mldsa::sample::try_expand_a(Set::MlDsa65, &p.rho);
    let mut m = vec![vec![0u32; 1280]; 1280];
    for j in 0..1280 {
        let mut e = vec![0u32; 1280];
        e[j] = 1;
        let col = pieces::times_a(&a, &e);
        for i in 0..1280 {
            m[i][j] = col[i];
        }
    }
    let mut key = solve(m, (0..1280).map(|i| sub(p.t[i], s2[i])).collect()).unwrap();
    key.extend_from_slice(&s2);
    let pk = Keys::decode(log.stored[0].as_ref().unwrap()).unwrap().pk.clone();
    is_the_key(&p, &pk, &key)
}

#[test]
fn a_coordinator_alone_cannot_forge_an_opening() {
    assert!(!coordinator_alone(true), "the coordinator alone holds the key and forged a stock signature");
}

#[test]
fn twin_with_items_the_forged_opening_is_refused() {
    assert!(!coordinator_alone(false));
}

/// Whether the three parties other than cheater hold keys at the end, with no honest party named.
fn finished(log: &Log, cheater: usize) -> bool {
    println!("done {}, rounds {}, named {:?}", log.done, log.rounds, log.named);
    (0..4).all(|i| i == cheater || (log.stored[i].is_some() && !log.named[i]))
}

/// Party 3 signs a hello whose keys fail the modulus check of ML-KEM (if bad), and is silent after.
fn bad_kem_key(bad: bool) -> bool {
    let mut s = setup("bad kem key");
    let mut keys = Hello::make(3, 0, &s.sigma[3], &s.sk[3], &s.purpose.identities, &s.pi).unwrap().keys;
    for i in 0..3 {
        if bad {
            keys[i][0] = 0xff;
            keys[i][1] = 0xff;
        }
    }
    let h = hello_with(&s, 3, 0, keys);
    let log = drive(&mut s, &mut |j, req, r| match (j, req) {
        (3, Request::Start) => Some(Reply::Hello(h.clone())),
        (3, _) => None,
        _ => r,
    });
    finished(&log, 3)
}

#[test]
fn a_hello_with_a_malformed_kem_key_does_not_stall_the_run() {
    assert!(bad_kem_key(true));
}

#[test]
fn twin_a_hello_with_good_keys_then_silence() {
    assert!(bad_kem_key(false));
}

/// Dealer 0 signs items under another key hash (if hash), which the coordinator drops, or with false bytes. It forwards
/// nothing, and if silent holds it answers nothing after its dealings.
fn wrong_key_hash(hash: bool, silent: bool) -> Log {
    let mut s = setup("wrong key hash");
    let (sk, ids, pi) = (s.sk[0].clone(), s.purpose.identities.clone(), s.pi);
    drive(&mut s, &mut |j, req, r| match (j, req, r) {
        (0, Request::Start, r) => r,
        (0, _, Some(Reply::Deal(mut d))) => {
            for item in d.items.iter_mut() {
                if hash { item.key_hash[0] ^= 1 } else { item.masked[0] ^= 1 }
            }
            d.resign(&sk, &ids, &pi).unwrap();
            Some(Reply::Deal(d))
        }
        (0, Request::Forward { .. }, _) => None,
        (0, _, r) => {
            if silent {
                None
            } else {
                r
            }
        }
        (_, _, r) => r,
    })
}

#[test]
fn items_under_another_key_hash_do_not_stall_the_run() {
    let log = wrong_key_hash(true, true);
    assert!(finished(&log, 0) && !log.named[0]);
}

#[test]
fn items_under_another_key_hash_beside_an_accept_do_not_stall_the_run() {
    assert!(finished(&wrong_key_hash(true, false), 0));
}

#[test]
fn twin_items_with_false_bytes_name_the_dealer() {
    let log = wrong_key_hash(false, true);
    assert!(finished(&log, 0) && log.named[0]);
}

/// Party 3 answers each list with Missing (if missing), or is silent from the list on.
fn always_missing(missing: bool) -> bool {
    let mut s = setup("always missing");
    let log = drive(&mut s, &mut |j, req, r| match (j, req) {
        (3, Request::Start | Request::Hellos(_)) => r,
        (3, Request::List { .. }) if missing => Some(Reply::Missing(vec![(0, 1)])),
        (3, _) => None,
        _ => r,
    });
    finished(&log, 3)
}

#[test]
fn a_party_that_always_says_missing_does_not_stall_the_run() {
    assert!(always_missing(true));
}

#[test]
fn twin_a_party_silent_from_the_list() {
    assert!(always_missing(false));
}

fn empty() -> Log {
    Log { pairs: Vec::new(), stored: vec![None; 4], done: false, named: [false; 4], rounds: 0 }
}

/// Whether party l holds keys whose pair keys are not zero and agree with those of the honest others.
fn repaired(s: &Setup, log: &Log, l: usize, cheater: Option<usize>) -> bool {
    println!(
        "done {}, rounds {}, named {:?}, keys {}",
        log.done,
        log.rounds,
        log.named,
        log.stored[l].is_some()
    );
    let Some(b) = &log.stored[l] else { return false };
    let k = Keys::decode(b).unwrap();
    (0..4).all(|i| {
        i == l || Some(i) == cheater || {
            let o = Keys::decode(&s.parties[i].stored().unwrap()).unwrap();
            k.pair[i] != [0; 32] && k.pair[i] == o.pair[l]
        }
    })
}

/// Party l falls silent from a step on, loses its purpose seed, and comes back under a new one at draw 1.
#[cfg(feature = "cheat")]
fn lost_seed(l: usize, from: Step) -> bool {
    let mut s = setup("lost seed");
    s.parties[l].cheat(Lie::Silent(from));
    let mut c = first_coordinator(&s.purpose);
    let log = go(&mut s, &mut c, empty(), &mut honest);
    assert!(log.done && log.stored[l].is_none());
    s.parties[l] = named(Party::redraw(l, &s.purpose, &s.sk[l], 1, &[5; 32]).unwrap());
    assert!(c.repair(l));
    let log = go(&mut s, &mut c, log, &mut honest);
    repaired(&s, &log, l, None)
}

#[cfg(feature = "cheat")]
#[test]
fn a_party_that_lost_its_seed_after_it_dealt_is_repaired() {
    assert!(lost_seed(2, Step::Accept));
}

#[cfg(feature = "cheat")]
#[test]
fn a_listed_party_that_lost_its_seed_after_it_dealt_is_repaired() {
    assert!(lost_seed(1, Step::Accept));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_party_that_lost_its_seed_before_its_hello_is_repaired() {
    assert!(lost_seed(2, Step::Hello));
}

/// Honest party 3 misses the run. In its repair listed party 0 deals it false bytes (1), or deals nothing and
/// forwards false bytes (2), or deals and forwards nothing (0). The callers ask for the repair up to three times.
#[cfg(feature = "cheat")]
fn lie_in_repair(kind: u8) -> bool {
    let mut s = setup("lie in repair");
    s.parties[3].cheat(Lie::Silent(Step::Hello));
    let mut c = first_coordinator(&s.purpose);
    let mut log = go(&mut s, &mut c, empty(), &mut honest);
    assert!(log.done && log.stored[3].is_none());
    s.parties[3].honest();
    match kind {
        1 => s.parties[0].cheat(Lie::FalseDeal(Some(3))),
        2 => s.parties[0].cheat(Lie::FalseForward),
        _ => s.parties[0].cheat(Lie::SilentAt(Step::Forward)),
    }
    if kind != 1 {
        s.parties[0].cheat(Lie::SilentAt(Step::Deal));
    }
    for _ in 0..3 {
        if c.repair(3) {
            log = go(&mut s, &mut c, log, &mut honest);
        }
    }
    repaired(&s, &log, 3, Some(0))
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_dealing_does_not_stop_a_repair() {
    assert!(lie_in_repair(1));
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_forward_does_not_stop_a_repair() {
    assert!(lie_in_repair(2));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_silent_dealer_does_not_stop_a_repair() {
    assert!(lie_in_repair(0));
}
