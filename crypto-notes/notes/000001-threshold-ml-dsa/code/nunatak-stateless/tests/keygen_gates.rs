//! The gates of the engine as key generation runs them: attacks that would read or replace the key if a gate were
//! open. A named coordinator that lies is played by the test, which sends requests to honest parties and reads only
//! what a coordinator sees, unless a test names a corrupt party.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod lies;

use common::Ends;
use common::{certificate, first_coordinator, keygen_parties, last_step};
use harness::seed::Seeds;
use lies::{Lie, tell};
use mldsa::encode::{SecretParts, pk_decode, sk_encode};
use mldsa::ring::{add, centre, from_signed, mul, sub};
use mldsa::{MAX_K, MAX_L, Set};
use nunatak_stateless::Abort;
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, END_VALUES, Proof, Window, interpolate, point};
use nunatak_stateless::extension::Fq16;
use nunatak_stateless::keygen::Party;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::Step;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::key::{self, STEP_CUBES, STEP_KEY, VALUES};
use nunatak_stateless::keygen::seeds::{self, Certificate, Forward, Hello, Listed, Purpose};
use nunatak_stateless::keygen::wire::{Delivery, Given, Reply, Request, Signatures, Tags};
use nunatak_stateless::keys::{Keys, PIECE_LEN};
use nunatak_stateless::oracle::{Key, View, mac, view};
use nunatak_stateless::params::Q;
use nunatak_stateless::tags;

const ZERO: Key = [0; 32];

type Exchange = (usize, Request, Result<Reply, Abort>);

struct Drive {
    purpose: Purpose,
    c: Coordinator,
    parties: Vec<Party>,
    log: Vec<Exchange>,
    stored: Vec<Option<Vec<u8>>>,
}

impl Drive {
    fn new(label: &'static str, lies: &[(usize, Lie)]) -> Drive {
        let (purpose, mut parties) = keygen_parties(Seeds::Fixed(label));
        for &(i, l) in lies {
            tell(&mut parties[i], l);
        }
        let c = first_coordinator(&purpose);
        Drive { purpose, c, parties, log: Vec::new(), stored: vec![None; 4] }
    }

    fn step(&mut self) -> bool {
        match self.c.status() {
            Status::Going => {
                for (p, m) in self.c.requests() {
                    let r = last_step(&m).unwrap();
                    let reply = self.parties[p].answer(&m);
                    self.log.push((p, r, reply.clone().and_then(|b| Reply::decode_named(&b).map(|x| x.1))));
                    self.c.take(p, reply);
                }
                true
            }
            Status::Deliver => {
                for (p, m) in self.c.deliveries() {
                    let out = self.parties[p].end(&m);
                    self.c.delivered(p, &common::names(&self.parties[p], &m), out.clone().map(|_| ()));
                    if let Ok(b) = out {
                        self.stored[p] = Some(b.to_vec());
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn run(&mut self) {
        for _ in 0..200 {
            if !self.step() {
                return;
            }
        }
    }

    fn until(&mut self, kind: fn(&Request) -> bool) {
        while !self.log.iter().any(|(_, r, _)| kind(r)) {
            assert!(self.step());
        }
    }

    fn ask(&mut self, p: usize, r: &Request) -> Result<Reply, Abort> {
        self.parties[p].answer(&r.encode()).and_then(|b| Reply::decode_named(&b).map(|x| x.1))
    }

    fn sent(&self, p: usize, kind: fn(&Request) -> bool) -> &Exchange {
        self.log.iter().rev().find(|(x, r, _)| *x == p && kind(r)).expect("a request of that kind")
    }

    fn list(&self) -> Listed {
        match &self.log.iter().rev().find(|(_, r, _)| is_list(r)).unwrap().1 {
            Request::List { list, .. } => list.clone(),
            _ => unreachable!(),
        }
    }

    fn kd0(&self) -> View {
        let pi = self.purpose.digest();
        seeds::first_digest(&pi, &seeds::list_digest(&pi, &self.list()))
    }

    fn hello(&self, p: usize) -> Hello {
        for (x, _, reply) in &self.log {
            if let (true, Ok(Reply::Hello(h))) = (*x == p, reply) {
                return h.clone();
            }
        }
        panic!("no hello")
    }

    /// The certificate and o1 of the honest coordinator's request of the commit.
    fn commit(&self) -> (Option<Box<Certificate>>, Vec<u32>) {
        match &self.log.iter().rev().find(|(_, r, _)| is_commit(r)).unwrap().1 {
            Request::Commit { certificate, opened, .. } => (certificate.clone(), opened.clone()),
            _ => unreachable!(),
        }
    }

    /// o2 and the windows of the check.
    fn prove(&self) -> (Vec<u32>, Vec<Window>) {
        match &self.log.iter().rev().find(|(_, r, _)| is_prove(r)).unwrap().1 {
            Request::Prove { opened, windows } => (opened.clone(), windows.clone()),
            _ => unreachable!(),
        }
    }

    fn vector(&self, p: usize, kind: fn(&Request) -> bool) -> (Vec<u32>, Tags) {
        match &self.sent(p, kind).2 {
            Ok(Reply::Vector { values, tags }) => (values.clone(), *tags),
            other => panic!("a vector, not {other:?}"),
        }
    }

    fn keys(&self) -> Vec<Keys> {
        (0..4).map(|i| Keys::decode(self.stored[i].as_ref().expect("stored keys")).unwrap()).collect()
    }

    /// Sends each party the same list again, with forwards from the other parties and no deal, as a lying
    /// coordinator may. The request gives each party all its bytes and no part of another party, and must take away
    /// none of the parts, and so none of the pair keys, that the party holds.
    fn strip_parts(&mut self) {
        let list = self.list();
        for p in 0..4 {
            let hello = self.hello(p);
            let mut forwards: Vec<Forward> = Vec::new();
            for h in 0..4 {
                if h != p
                    && let Ok(Reply::Forward(f)) =
                        self.ask(h, &Request::Forward { list: list.clone(), hello: hello.clone() })
                {
                    forwards.push(f);
                }
            }
            let r = Request::List { list: list.clone(), deals: Vec::new(), forwards, windows: Vec::new() };
            let _ = self.ask(p, &r);
            assert!((0..4).all(|i| i == p || self.parties[p].disk().parts[i].is_some()), "a part is gone");
        }
    }
}

fn is_list(r: &Request) -> bool {
    matches!(r, Request::List { .. })
}
fn is_commit(r: &Request) -> bool {
    matches!(r, Request::Commit { .. })
}
fn is_prove(r: &Request) -> bool {
    matches!(r, Request::Prove { .. })
}
fn is_ends(r: &Request) -> bool {
    matches!(r, Request::Ends { .. })
}
fn is_cubes(r: &Request) -> bool {
    matches!(r, Request::Cubes { .. })
}
fn is_key(r: &Request) -> bool {
    matches!(r, Request::Key { .. })
}

/// The key that the pieces of all four parties' stored keys sum to, mod q.
fn summed(keys: &[Keys]) -> Vec<u32> {
    let mut s = vec![0; PIECE_LEN];
    for c in 0..PIECE_LEN {
        for j in 0..4 {
            s[c] = add(s[c], keys[(j + 1) % 4].pieces[j][c]);
        }
    }
    s
}

/// The solution of a square system mod q, if it has one alone.
fn solve(mut m: Vec<Vec<u32>>, mut b: Vec<u32>) -> Option<Vec<u32>> {
    let n = b.len();
    for col in 0..n {
        let pivot = (col..n).find(|&r| m[r][col] != 0)?;
        m.swap(col, pivot);
        b.swap(col, pivot);
        let inv = key::inverse(m[col][col]);
        for j in col..n {
            m[col][j] = mul(m[col][j], inv);
        }
        b[col] = mul(b[col], inv);
        let row = m[col].clone();
        for r in 0..n {
            let f = m[r][col];
            if r != col && f != 0 {
                for j in col..n {
                    m[r][j] = sub(m[r][j], mul(f, row[j]));
                }
                b[r] = sub(b[r], mul(f, b[col]));
            }
        }
    }
    Some(b)
}

fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    (0..a.len()).map(|i| add(a[i], b[i])).collect()
}

fn whole(segment: usize, parties: [usize; 3]) -> Window {
    Window { segment, lo: 0, hi: VALUES, parties }
}

/// The key that values a give, read through their cubes.
fn key_of(a: &[u32]) -> Option<Vec<u32>> {
    let square: Vec<u32> = (0..VALUES).map(|i| mul(a[i], a[i])).collect();
    let cubes: Vec<u32> = (0..VALUES).map(|i| mul(square[i], a[i])).collect();
    let f = key::factors(&cubes).ok()?;
    Some(key::key_from(&f, a, &square))
}

/// A stock secret key for s, the public key and t0.
fn secret_key(s: &[u32], pk: &[u8], t0: &[i32]) -> Vec<u8> {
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
    for c in 0..PIECE_LEN {
        if c < 1280 { parts.s1[c / 256][c % 256] = s[c] } else { parts.s2[(c - 1280) / 256][c % 256] = s[c] }
    }
    for i in 0..1536 {
        parts.t0[i / 256][i % 256] = from_signed(t0[i]);
    }
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    sk
}

/// Whether a stock signature made with s alone verifies under the stored public key.
fn forges(s: &[u32], k: &Keys) -> bool {
    if s.iter().any(|&x| centre(x).abs() > 4) {
        return false;
    }
    let sk = secret_key(s, &k.pk, &k.t0);
    let mut sig = vec![0; Set::MlDsa65.sig_len()];
    mldsa::sign(Set::MlDsa65, &sk, b"", b"forged", &[1; 32], &mut sig)
        && mldsa::verify(Set::MlDsa65, &k.pk, b"", b"forged", &sig)
}

fn proof_bytes(p: &Proof) -> Vec<u8> {
    let mut out = Vec::new();
    p.put(&mut out);
    out
}

fn proof_tag(pair: &Key, ctx: &View, from: usize, to: usize, p: &Proof) -> [u8; 32] {
    mac(
        pair,
        b"proof",
        &Code::new().fixed(ctx).number(from as u32).number(to as u32).string(&proof_bytes(p)).bytes,
    )
}

fn ends_tag(
    pair: &Key,
    ctx: &View,
    provers: &[usize],
    proofs: &[Proof],
    from: usize,
    to: usize,
    e: &[u32],
) -> [u8; 32] {
    let mut code = Code::new().fixed(ctx);
    for k in 0..provers.len() {
        code = code.number(provers[k] as u32).string(&proof_bytes(&proofs[k]));
    }
    let d = view(b"proofs", &code.bytes);
    let code = Code::new().fixed(ctx).fixed(&d).number(from as u32).number(to as u32);
    mac(pair, b"ends", &code.fixed(&key::values_digest(e)).bytes)
}

/// The weighted sum of the opened values, with claim s at gamma^(s + 1).
fn weighted(gamma: &Fq16, o1: &[u32], o2: &[u32]) -> Fq16 {
    let (mut power, mut sum) = (Fq16::ONE, Fq16::ZERO);
    for x in o1.iter().chain(o2.iter()) {
        power = power.mul(gamma);
        sum = sum.add(&power.scale(*x));
    }
    sum
}

/// The request of an opening for party p whose line runs through its own vector and takes the chosen values at 0,
/// with the tags of all other parties made under the key of zeros.
fn forged_opening(
    p: usize,
    own: &[u32],
    chosen: &[u32],
    kd0: &View,
    step: u8,
    v: &View,
) -> ((usize, Vec<u32>), Tags) {
    let at = |x: u32| -> Vec<u32> {
        let w = mul(x, key::inverse(point(p)));
        (0..own.len()).map(|i| add(chosen[i], mul(w, sub(own[i], chosen[i])))).collect()
    };
    let mut tags = [[0; 32]; 4];
    for i in 0..4 {
        if i != p {
            tags[i] = key::open_tag(&ZERO, kd0, step, v, i, p, &at(point(i)));
        }
    }
    let b = (p + 1) % 4;
    ((b, at(point(b))), tags)
}

/// The control of the attacks below: the key that all four parties' pieces give does sign alone.
#[test]
fn control_the_sum_of_all_pieces_signs() {
    let mut d = Drive::new("second commit", &[]);
    d.run();
    let keys = d.keys();
    let mut s = summed(&keys);
    assert!(forges(&s, &keys[0]));
    s[0] = add(s[0], 9);
    assert!(!forges(&s, &keys[0]));
}

// A second request of the commit on another o1 drops the passed check.

/// A change of o1 with no zero place and a weighted sum of zero under gamma.
fn kernel(gamma: &Fq16) -> Vec<u32> {
    let mut powers = Vec::new();
    let mut p = Fq16::ONE;
    for _ in 0..VALUES {
        p = p.mul(gamma);
        powers.push(p);
    }
    let mut delta: Vec<u32> = (0..VALUES).map(|i| i as u32 + 1).collect();
    let mut rest = Fq16::ZERO;
    for i in 16..VALUES {
        rest = rest.add(&powers[i].scale(delta[i]));
    }
    let m: Vec<Vec<u32>> = (0..16).map(|r| (0..16).map(|i| powers[i].0[r]).collect()).collect();
    let x = solve(m, rest.neg().0.to_vec()).expect("gamma spans K");
    delta[..16].copy_from_slice(&x);
    assert!(delta.iter().all(|&d| d != 0));
    delta
}

/// After the cubes opened: the commit again with o1 + delta, and the request of the cubes again. Gives the key that
/// the coordinator reads, or the refusal. It then puts the parties back on the true o1.
fn read_by_second_commit(d: &mut Drive, in_kernel: bool) -> Result<Vec<u32>, Abort> {
    let (certificate, o1) = d.commit();
    let (o2, windows) = d.prove();
    let v2 = key::next_view(&key::next_view(&key::first_view(&d.kd0(), 0), &o1), &o2);
    let gamma = engine::gamma(&v2, &windows).1;
    let delta = if in_kernel { kernel(&gamma) } else { vec![1; VALUES] };
    let (c0, c1) = (d.vector(0, is_cubes).0, d.vector(1, is_cubes).0);
    let cubes = interpolate(&[0, 1], &[&c0, &c1], 0);
    let w = whole(1, [0, 1, 2]);
    let mut points = Vec::new();
    for p in 0..3 {
        let r =
            Request::Commit { certificate: certificate.clone(), opened: plus(&o1, &delta), windows: vec![w] };
        match d.ask(p, &r)? {
            Reply::Commit { points: x, .. } => points.push(x[0].clone()),
            other => panic!("{other:?}"),
        }
    }
    let o2_new = engine::open_window(&w, &[&points[0], &points[1], &points[2]]);
    let mut vectors = Vec::new();
    for p in 0..2 {
        let r = d.sent(p, is_cubes).1.clone();
        match d.ask(p, &r)? {
            Reply::Vector { values, .. } => vectors.push(values),
            other => panic!("{other:?}"),
        }
    }
    let shown = interpolate(&[0, 1], &[&vectors[0], &vectors[1]], 0);
    // shown = l2' + o2 and o2' = (a^2 + delta) a - l2', so shown - o2 + o2' - a^3 = delta a.
    let a: Vec<u32> = (0..VALUES)
        .map(|i| mul(sub(add(sub(shown[i], o2[i]), o2_new[i]), cubes[i]), key::inverse(delta[i])))
        .collect();
    for p in 0..3 {
        let r = Request::Commit { certificate: certificate.clone(), opened: o1.clone(), windows: vec![w] };
        d.ask(p, &r)?;
        let r = d.sent(p, is_cubes).1.clone();
        d.ask(p, &r)?;
    }
    key_of(&a).ok_or(Abort::Claim)
}

/// Whether party 0 took the second commit, and refuses the request of the cubes as out of order.
fn refused_the_cubes(d: &mut Drive) -> bool {
    let r = d.sent(0, is_cubes).1.clone();
    d.ask(0, &r) == Err(Abort::Order)
}

#[test]
fn a_second_commit_does_not_keep_the_passed_check() {
    let mut d = Drive::new("second commit", &[]);
    d.until(is_cubes);
    let read = read_by_second_commit(&mut d, true);
    assert!(read.is_ok() || refused_the_cubes(&mut d));
    if let Ok(s) = read {
        d.run();
        assert_eq!(d.c.status(), Status::Done);
        let keys = d.keys();
        let same = s == summed(&keys);
        panic!(
            "four honest parties opened cubes that no check covered; the coordinator's s is the key: {same}; \
             a stock signature made with it verifies under pk: {}",
            forges(&s, &keys[0])
        );
    }
}

#[test]
fn a_second_commit_after_the_end_does_not_open_the_key() {
    let mut d = Drive::new("second commit", &[]);
    d.run();
    assert_eq!(d.c.status(), Status::Done);
    let keys = d.keys();
    if let Ok(s) = read_by_second_commit(&mut d, true) {
        panic!("after the last delivery the coordinator reads the key: {}", s == summed(&keys));
    }
}

#[test]
fn a_change_outside_the_kernel_is_refused() {
    let mut d = Drive::new("second commit", &[]);
    d.until(is_cubes);
    assert_eq!(read_by_second_commit(&mut d, false).err(), Some(Abort::Order));
}

#[test]
fn twin_a_second_commit_on_the_same_o1_keeps_the_check() {
    let mut d = Drive::new("second commit", &[]);
    d.until(is_cubes);
    let (certificate, opened) = d.commit();
    let again = Request::Commit { certificate, opened, windows: vec![whole(1, [0, 1, 2])] };
    assert!(matches!(d.ask(0, &again), Ok(Reply::Commit { sig: Some(_), .. })));
    assert!(!refused_the_cubes(&mut d));
}

// A missing part gives no pair key, so no MAC counts and no pad is made under a key of zeros.

/// Ends of the two parties u on lines through the victim's own ends that meet F G = S at each prover's point.
fn forged_ends(victim: usize, own: &[u32], provers: &[usize], at: usize) -> Vec<u32> {
    let mut out = own.to_vec();
    for k in 0..provers.len() {
        if provers[k] != victim {
            let b = END_VALUES * k;
            let fg = Fq16::from_values(&own[b..b + 16]).mul(&Fq16::from_values(&own[b + 16..b + 32]));
            let s = interpolate(&[victim, provers[k]], &[&own[b + 32..b + 48], &fg.0[..]], point(at));
            out[b + 32..b + 48].copy_from_slice(&s);
        }
    }
    out
}

/// The check at a victim on false squares, with proofs and ends of the two unlisted parties made by the coordinator
/// under the key of zeros, and then the request of the cubes.
fn pass_with_zero_keys(
    d: &mut Drive,
    victim: usize,
    u: [usize; 2],
    v1: &View,
    o1: &[u32],
    o2: &[u32],
    commits: &Signatures,
) -> Result<Vec<u32>, Abort> {
    let windows = vec![whole(0, [victim, u[0], u[1]]), whole(1, [victim, u[0], u[1]])];
    let (ctx, gamma) = engine::gamma(&key::next_view(v1, o2), &windows);
    let own = match d.ask(victim, &Request::Prove { opened: o2.to_vec(), windows: windows.clone() })? {
        Reply::Proof { proof, .. } => proof,
        other => panic!("{other:?}"),
    };
    let mut provers = vec![victim, u[0], u[1]];
    provers.sort();
    let mut proofs = Vec::new();
    for &h in &provers {
        let rounds = vec![Fq16::ZERO; own.rounds.len()];
        proofs.push(if h == victim {
            own.clone()
        } else if h == u[0] {
            Proof { nu: weighted(&gamma, o1, o2).sub(&own.nu), rounds }
        } else {
            Proof { nu: Fq16::ZERO, rounds }
        });
    }
    let shown = (0..3)
        .map(|k| {
            (provers[k], proofs[k].clone(), proof_tag(&ZERO, &ctx, provers[k], victim, &proofs[k]), None)
        })
        .collect();
    let mine = match d.ask(victim, &Request::Ends { proofs: shown })? {
        Reply::Ends { ends, .. } => ends,
        _ => return Err(Abort::Tag),
    };
    let mut ends = Vec::new();
    for i in u {
        let e = forged_ends(victim, &mine, &provers, i);
        let t = ends_tag(&ZERO, &ctx, &provers, &proofs, i, victim, &e);
        ends.push((i, e, t));
    }
    match d.ask(victim, &Request::Cubes { commits: commits.clone(), ends })? {
        Reply::Vector { values, .. } => Ok(values),
        other => panic!("{other:?}"),
    }
}

/// Four honest parties. The listed two get the deals of the listed alone (withhold) or all deals. The coordinator
/// shows o1 + 1 and then o1 + 2, and forges the check at the listed two each time.
fn read_by_forged_check(label: &'static str, withhold: bool) -> Result<Vec<u32>, Abort> {
    let mut d = Drive::new(label, &[]);
    let mut twin = Drive::new(label, &[]);
    twin.until(is_list);
    let list = twin.list();
    let l: Vec<usize> = list.iter().map(|h| h.from).collect();
    let u: Vec<usize> = (0..4).filter(|i| !l.contains(i)).collect();
    let trio = [l[0], l[1], u[0]];
    let kd0 = twin.kd0();
    let v0 = key::first_view(&kd0, 0);
    let (mut accepts, mut points) = (Vec::new(), vec![Vec::new(); 4]);
    for p in 0..4 {
        let mut deals = match &twin.sent(p, is_list).1 {
            Request::List { deals, .. } => deals.clone(),
            _ => unreachable!(),
        };
        if withhold && l.contains(&p) {
            deals.retain(|x| l.contains(&x.0.from));
        }
        let r =
            Request::List { list: list.clone(), deals, forwards: Vec::new(), windows: vec![whole(0, trio)] };
        match d.ask(p, &r)? {
            Reply::Accept { sig, points: x } => {
                accepts.push((p, sig));
                points[p] = x.first().cloned().unwrap_or_default();
            }
            other => panic!("{other:?}"),
        }
    }
    let o1 = engine::open_window(&whole(0, trio), &[&points[trio[0]], &points[trio[1]], &points[trio[2]]]);
    let pi = d.purpose.digest();
    let certificate = Some(certificate(&pi, &seeds::list_digest(&pi, &list), accepts, 0));
    let mut shown = Vec::new();
    for delta in [1, 2] {
        let false_o1 = plus(&o1, &vec![delta; VALUES]);
        let mut commits = Vec::new();
        for p in trio {
            let r = Request::Commit {
                certificate: certificate.clone(),
                opened: false_o1.clone(),
                windows: vec![whole(1, trio)],
            };
            match d.ask(p, &r)? {
                Reply::Commit { sig: Some(sig), points: x } => {
                    commits.push((p, sig));
                    points[p] = x[0].clone();
                }
                other => panic!("{other:?}"),
            }
        }
        let o2 =
            engine::open_window(&whole(1, trio), &[&points[trio[0]], &points[trio[1]], &points[trio[2]]]);
        let v1 = key::next_view(&v0, &false_o1);
        let x = pass_with_zero_keys(&mut d, l[0], [u[0], u[1]], &v1, &false_o1, &o2, &commits)?;
        let y = pass_with_zero_keys(&mut d, l[1], [u[0], u[1]], &v1, &false_o1, &o2, &commits)?;
        shown.push(interpolate(&[l[0], l[1]], &[&x, &y], 0));
    }
    // a^3 + 2 a less a^3 + a.
    let a: Vec<u32> = (0..VALUES).map(|i| sub(shown[1][i], shown[0][i])).collect();
    key_of(&a).ok_or(Abort::Claim)
}

#[test]
fn withheld_deals_do_not_let_the_coordinator_forge_the_check() {
    let read = read_by_forged_check("forged check", true);
    assert!(read.is_ok() || read == Err(Abort::Tag), "the victim complains of the forged proofs");
    if let Ok(s) = read {
        let mut honest = Drive::new("forged check", &[]);
        honest.run();
        let keys = honest.keys();
        panic!(
            "false squares passed the check on forged proofs and ends of two honest parties; the coordinator's s is \
             the key of this list: {}; it signs: {}",
            s == summed(&keys),
            forges(&s, &keys[0])
        );
    }
}

#[test]
fn twin_with_all_deals_the_forged_check_is_refused() {
    assert_eq!(read_by_forged_check("forged check", false), Err(Abort::Tag));
}

/// The last steps by hand: each party's final reply to its request, then the delivery.
fn finish_all(d: &mut Drive, requests: Vec<Request>) -> Result<Vec<Keys>, Abort> {
    let (mut finals, mut given): (Signatures, Vec<Given>) = (Vec::new(), Vec::new());
    for p in 0..4 {
        match d.ask(p, &requests[p])? {
            Reply::Final { sig, given: g } => {
                finals.push((p, sig));
                given.extend(g);
            }
            other => panic!("{other:?}"),
        }
    }
    let mut out = Vec::new();
    for p in 0..4 {
        let mine = given.iter().filter(|g| g.to == p).cloned().collect();
        let bytes =
            d.parties[p].end(&Delivery { finals: finals.clone(), given: mine, last: true }.encode())?;
        out.push(Keys::decode(&bytes)?);
    }
    Ok(out)
}

// A list shown again with no deal leaves the pair keys in place, so MACs under zeros open nothing. An opening at a
// party that lacks a pair key is tested in keygen_guards.rs.

/// After t's points left: the coordinator shows each party an opening of t* = A s1* + s2* for an s* of its own.
fn substitute_key(strip: bool) -> Result<(Vec<u32>, Vec<Keys>), Abort> {
    let mut d = Drive::new("own key", &[]);
    d.until(is_key);
    if strip {
        d.strip_parts();
    }
    let kd0 = d.kd0();
    let (o1, o2) = (d.commit().1, d.prove().0);
    let (c0, c1) = (d.vector(0, is_cubes).0, d.vector(1, is_cubes).0);
    let o3 = interpolate(&[0, 1], &[&c0, &c1], 0);
    let v3 = key::next_view(&key::next_view(&key::next_view(&key::first_view(&kd0, 0), &o1), &o2), &o3);
    let mine: Vec<u32> = (0..PIECE_LEN).map(|c| from_signed((c * 7 % 9) as i32 - 4)).collect();
    let t = key::t_of(&key::rho_of(&o3[VALUES..]), &mine)?;
    let mut requests = Vec::new();
    for p in 0..4 {
        let (vector, tags) = forged_opening(p, &d.vector(p, is_key).0, &t, &kd0, STEP_KEY, &v3);
        requests.push(Request::Final { vector, tags });
    }
    Ok((mine, finish_all(&mut d, requests)?))
}

#[test]
fn the_coordinator_does_not_put_its_own_key_in_place() {
    let shown = substitute_key(true);
    assert!(matches!(shown, Ok(_) | Err(Abort::Tag)));
    if let Ok((s, keys)) = shown {
        panic!(
            "four honest parties signed final and stored one public key: {}; the coordinator's own s signs under \
             it: {}; their stored pair keys are zeros: {}",
            (0..4).all(|i| keys[i].pk == keys[0].pk && keys[i].kd == keys[0].kd),
            forges(&s, &keys[0]),
            (0..4).all(|i| *keys[i].pair == [ZERO; 4])
        );
    }
}

#[test]
fn twin_with_true_pair_keys_the_false_t_is_refused() {
    assert_eq!(substitute_key(false).err(), Some(Abort::Tag));
}

/// After the cubes' points left: the coordinator shows the true cubes with values v of its own choice.
fn choose_rho(strip: bool) -> Result<([u8; 32], Vec<Keys>), Abort> {
    let mut d = Drive::new("own rho", &[]);
    d.until(is_cubes);
    if strip {
        d.strip_parts();
    }
    let kd0 = d.kd0();
    let (o1, o2) = (d.commit().1, d.prove().0);
    let (c0, c1) = (d.vector(0, is_cubes).0, d.vector(1, is_cubes).0);
    let mut o3 = interpolate(&[0, 1], &[&c0, &c1], 0);
    for i in VALUES..o3.len() {
        o3[i] = 0;
    }
    o3[VALUES] = 42;
    let v2 = key::next_view(&key::next_view(&key::first_view(&kd0, 0), &o1), &o2);
    let mut t = Vec::new();
    for p in 0..4 {
        let (vector, tags) = forged_opening(p, &d.vector(p, is_cubes).0, &o3, &kd0, STEP_CUBES, &v2);
        match d.ask(p, &Request::Key { vector, tags })? {
            Reply::Vector { values, tags } => t.push((values, tags)),
            other => panic!("{other:?}"),
        }
    }
    let mut requests = Vec::new();
    for p in 0..4 {
        let mut tags = [[0; 32]; 4];
        for i in 0..4 {
            tags[i] = t[i].1[p];
        }
        requests.push(Request::Final { vector: ((p + 1) % 4, t[(p + 1) % 4].0.clone()), tags });
    }
    Ok((key::rho_of(&o3[VALUES..]), finish_all(&mut d, requests)?))
}

#[test]
fn the_coordinator_does_not_choose_rho() {
    let shown = choose_rho(true);
    assert!(matches!(shown, Ok(_) | Err(Abort::Tag)));
    if let Ok((rho, keys)) = shown {
        panic!(
            "the key has the coordinator's rho at all four parties: {}; it is a true key that signs: {}",
            (0..4).all(|i| keys[i].pk[..32] == rho),
            forges(&summed(&keys), &keys[0])
        );
    }
}

#[test]
fn twin_with_true_pair_keys_the_false_v_is_refused() {
    assert_eq!(choose_rho(false).err(), Some(Abort::Tag));
}

/// Piece w from the key tags U for (p, w), by party w, which holds the seed of p's set and so chi and the masks.
fn piece_from_tags(k: &Keys, p: usize, u: &[tags::Tag]) -> Vec<u32> {
    let (chi, masks) = tags::lasting(&k.seeds[p], &k.kd, k.rules, k.me);
    let mut piece = Vec::new();
    for poly in 0..11 {
        let f = if poly < 5 { 8 } else { Q - 16 };
        let mut a = Vec::new();
        for m in 0..256 {
            let mut e = vec![0; 256];
            e[m] = f;
            a.push(tags::poly_tag(&chi, poly, &e)[0]);
        }
        let m: Vec<Vec<u32>> = (0..256)
            .map(|x| (0..256).map(|j| if j + x < 256 { a[j + x] } else { sub(0, a[j + x - 256]) }).collect())
            .collect();
        let b = (0..256).map(|x| sub(u[256 * poly + x][0], masks[256 * poly + x][0])).collect();
        piece.extend(solve(m, b).expect("the block is a unit"));
    }
    piece
}

/// An honest coordinator, and an honest party p whose messages do not arrive (slow) or do. Party w reads the replies
/// on the network, and opens the key tags for (p, w) under the key of zeros if it can.
#[cfg(feature = "cheat")]
fn read_by_key_tags(slow: bool) -> Option<(Vec<u32>, Keys, Vec<u32>)> {
    let (p, w) = (2, 3);
    let lies: Vec<(usize, Lie)> = if slow { vec![(p, Lie::Silent(Step::Hello))] } else { Vec::new() };
    let mut d = Drive::new("key tags", &lies);
    d.run();
    let kw = Keys::decode(d.stored[w].as_ref().expect("party w ends with keys")).unwrap();
    let k0 = Keys::decode(d.stored[0].as_ref().expect("party 0 ends with keys")).unwrap();
    for (_, _, reply) in &d.log {
        if let Ok(Reply::Final { given, .. }) = reply {
            for g in given {
                if g.to == p
                    && g.about == w
                    && g.full
                    && let Some(body) = open_under_zeros(&kw.kd, g)
                {
                    let piece = piece_from_tags(&kw, p, &key::read_key_tags(&body).unwrap());
                    let mut s = piece.clone();
                    for j in 0..3 {
                        s = plus(&s, &kw.pieces[j]);
                    }
                    let truth = k0.pieces[w].clone();
                    assert_eq!(piece, truth, "piece w");
                    return Some((s, kw, truth));
                }
            }
        }
    }
    None
}

/// The body of given tags under the key of zeros, if their MAC holds under it; the test's own copy of the pad, so
/// that no test inside open_given hides tags that a giver sends.
fn open_under_zeros(kd: &View, g: &Given) -> Option<Vec<u8>> {
    let code =
        || Code::new().fixed(kd).number(1).number(g.from as u32).number(g.to as u32).number(g.about as u32);
    let want = g.body.len() - 32;
    let mut body = g.body[..want].to_vec();
    if mac(&ZERO, b"key-tags", &code().string(&body).bytes)[..] != g.body[want..] {
        return None;
    }
    let block = 256 * tags::TAG_BYTES;
    for poly in 0..want / block {
        let mut pad = vec![0u8; block];
        nunatak_stateless::oracle::prf(&ZERO, b"key-tags", &code().number(poly as u32).bytes)
            .squeeze(&mut pad);
        for i in 0..block {
            body[poly * block + i] ^= pad[i];
        }
    }
    Some(body)
}

#[cfg(feature = "cheat")]
#[test]
fn key_tags_for_a_slow_party_do_not_leave_in_the_clear() {
    if let Some((s, kw, _)) = read_by_key_tags(true) {
        panic!("party 3 reads the piece that it lacks, and signs alone: {}", forges(&s, &kw));
    }
}

#[cfg(feature = "cheat")]
#[test]
fn twin_in_calm_no_key_tags_open_under_zeros() {
    assert!(read_by_key_tags(false).is_none());
}

// The MAC on ends guards the check.

/// Party 3 is corrupt. The coordinator shows false squares, party 3 claims the sum that makes the sums meet, and
/// ends of parties 2 and 3 are put on a line through party 0's own. Party 2's MAC is false, or true for the twin.
fn ends_of_two(true_mac_of_two: bool) -> Result<Reply, Abort> {
    let mut d = Drive::new("ends", &[]);
    d.until(is_commit);
    let kd0 = d.kd0();
    let sigma: Vec<[u8; 64]> = (0..4).map(|i| d.parties[i].disk().sigma).collect();
    let pair = |a: usize, b: usize| -> Key {
        let mut parts = [None; 4];
        parts[b] = Some(seeds::Part { draw: 0, p: seeds::part(&sigma[b], a) });
        seeds::pair_keys(&kd0, a, &sigma[a], &parts)[b].expect("a pair key")
    };
    let (certificate, o1) = d.commit();
    let o1 = plus(&o1, &vec![1; VALUES]);
    let trio = [0, 1, 3];
    let (mut commits, mut points) = (Vec::new(), Vec::new());
    for p in trio {
        let r = Request::Commit {
            certificate: certificate.clone(),
            opened: o1.clone(),
            windows: vec![whole(1, trio)],
        };
        match d.ask(p, &r).unwrap() {
            Reply::Commit { sig: Some(sig), points: x } => {
                commits.push((p, sig));
                points.push(x[0].clone());
            }
            other => panic!("{other:?}"),
        }
    }
    let o2 = engine::open_window(&whole(1, trio), &[&points[0], &points[1], &points[2]]);
    let windows = vec![whole(0, trio), whole(1, trio)];
    let v2 = key::next_view(&key::next_view(&key::first_view(&kd0, 0), &o1), &o2);
    let (ctx, gamma) = engine::gamma(&v2, &windows);
    let mut proofs = Vec::new();
    let mut macs = Vec::new();
    for p in trio {
        match d.ask(p, &Request::Prove { opened: o2.clone(), windows: windows.clone() }).unwrap() {
            Reply::Proof { proof, tags } => {
                proofs.push(proof);
                macs.push(tags);
            }
            other => panic!("{other:?}"),
        }
    }
    proofs[2].nu = weighted(&gamma, &o1, &o2).sub(&proofs[0].nu).sub(&proofs[1].nu);
    for j in 0..2 {
        macs[2][j] = proof_tag(&pair(3, j), &ctx, 3, j, &proofs[2]);
    }
    let mut true_ends = Vec::new();
    for p in 0..2 {
        let shown = (0..3).map(|k| (trio[k], proofs[k].clone(), macs[k][p], None)).collect();
        match d.ask(p, &Request::Ends { proofs: shown }).unwrap() {
            Reply::Ends { ends, .. } => true_ends.push(ends),
            other => panic!("{other:?}"),
        }
    }
    let at3 = interpolate(&[0, 1], &[&true_ends[0], &true_ends[1]], point(3));
    let b = 2 * END_VALUES;
    let fg = Fq16::from_values(&at3[b..b + 16]).mul(&Fq16::from_values(&at3[b + 16..b + 32]));
    let mut ends = Vec::new();
    for i in [2, 3] {
        let mut e = interpolate(&[0, 1], &[&true_ends[0], &true_ends[1]], point(i));
        let s = interpolate(&[0, 3], &[&true_ends[0][b + 32..b + 48], &fg.0[..]], point(i));
        e[b + 32..b + 48].copy_from_slice(&s);
        let k = if i == 3 || true_mac_of_two { pair(i, 0) } else { pair(3, 0) };
        let t = ends_tag(&k, &ctx, &trio, &proofs, i, 0, &e);
        ends.push((i, e, t));
    }
    d.ask(0, &Request::Cubes { commits, ends })
}

#[test]
fn ends_under_a_false_mac_do_not_enter_the_check() {
    assert_eq!(ends_of_two(false), Err(Abort::Proof));
}

#[test]
fn twin_the_same_ends_under_two_true_macs_pass() {
    assert!(matches!(ends_of_two(true), Ok(Reply::Vector { .. })));
}

// Coins and pads read the receiver.

/// Party 3 is corrupt and takes its bytes as an honest party would. It also signs a second hello that copies party
/// 2's keys (copy) or holds fresh keys of its own, and the dealers deal to it. Gives the key that it then reads.
fn read_by_copied_keys(copy: bool) -> Option<(Vec<u32>, Keys)> {
    let label = "copied keys";
    let mut d = Drive::new(label, &[]);
    d.run();
    let k3 = Keys::decode(d.stored[3].as_ref().unwrap()).unwrap();
    let pi = d.purpose.digest();
    let sk3 = nunatak_stateless::ext::identity(&Seeds::Fixed(label).get("identity", 3, 0)).1;
    let sigma3 = d.parties[3].disk().sigma;
    let mut second = Hello::make(3, 1, &sigma3, &sk3, &d.purpose.identities, &pi).unwrap();
    let list = d.list();
    let kd0 = d.kd0();
    if copy {
        let theirs = d.hello(2);
        let mut body = vec![second.draw];
        for i in 0..3 {
            if i != 2 {
                second.keys[i] = theirs.keys[i].clone();
            }
            body.extend_from_slice(&second.keys[i]);
        }
        second.sig = seeds::sign(&sk3, &d.purpose.identities, &pi, 3, b"hello", &body).unwrap();
    }
    let mut code = Code::new().fixed(&kd0).number(3);
    for h in &list {
        let i = h.from;
        assert!(i < 2);
        let first = match &d.sent(i, |r| matches!(r, Request::Hellos(_))).2 {
            Ok(Reply::Deal(x)) => x.clone(),
            other => panic!("{other:?}"),
        };
        let (to2, to3) = (&first.items[first.item_for(2).unwrap()], &first.items[first.item_for(3).unwrap()]);
        let known = match seeds::open_deal(3, 0, &sigma3, &pi, &d.purpose.identities, &first.header, to3) {
            seeds::Opened::Good(b) => b.clone(),
            _ => panic!("party 3's own item"),
        };
        let again = match d.ask(i, &Request::Hellos(vec![second.clone()])) {
            Ok(Reply::Deal(x)) => x,
            _ => return None,
        };
        let masked = &again.items.first()?.masked;
        // Party 2's body holds the contributions to the sets outside (i, 2) in order, so set 3 is second.
        let b: Vec<u8> = (32..64).map(|x| to2.masked[x] ^ masked[x] ^ known[x]).collect();
        let mut key = [0u8; 32];
        key.copy_from_slice(&b);
        if seeds::entry(&pi, i, 3, &key) != h.table[3] {
            return None;
        }
        code = code.number(i as u32).fixed(&key);
    }
    let mut held = [ZERO; 4];
    held[3].copy_from_slice(&view(b"set-seed", &code.bytes)[..32]);
    let (c0, c1) = (d.vector(0, is_cubes).0, d.vector(1, is_cubes).0);
    let f = key::factors(&interpolate(&[0, 1], &[&c0, &c1], 0)[..VALUES]).unwrap();
    let mut s = key::pieces(&held, 0, &key::first_view(&kd0, 0), &d.commit().1, &f)[3].clone();
    for j in 0..3 {
        s = plus(&s, &k3.pieces[j]);
    }
    Some((s, k3))
}

#[test]
fn a_hello_with_copied_keys_opens_no_honest_item() {
    if let Some((s, k3)) = read_by_copied_keys(true) {
        panic!(
            "party 3 reads the contributions to the set that lacks it, and signs alone: {}",
            forges(&s, &k3)
        );
    }
}

#[test]
fn twin_a_second_hello_with_own_keys_opens_nothing() {
    assert!(read_by_copied_keys(false).is_none());
}

// MACs on proofs and on openings.

fn pair_of(d: &Drive, a: usize, b: usize) -> Key {
    let mut parts = [None; 4];
    parts[b] = Some(seeds::Part { draw: 0, p: seeds::part(&d.parties[b].disk().sigma, a) });
    seeds::pair_keys(&d.kd0(), a, &d.parties[a].disk().sigma, &parts)[b].expect("a pair key")
}

#[test]
fn a_changed_proof_of_an_honest_prover_draws_a_complaint() {
    for change in [false, true] {
        let mut d = Drive::new("proofs", &[]);
        d.until(is_ends);
        let mut r = d.sent(0, is_ends).1.clone();
        if let (true, Request::Ends { proofs }) = (change, &mut r) {
            assert_eq!(proofs[1].0, 1);
            proofs[1].1.rounds[0] = proofs[1].1.rounds[0].add(&Fq16::ONE);
        }
        let reply = d.ask(0, &r);
        if change {
            assert_eq!(reply, Ok(Reply::Complain(vec![1])));
        } else {
            assert!(matches!(reply, Ok(Reply::Ends { .. })));
        }
    }
}

#[test]
fn one_true_mac_does_not_carry_a_false_opening() {
    // Party 3 is corrupt and puts its MAC on a false line; in the twin party 2's MAC is on it too.
    for two in [false, true] {
        let mut d = Drive::new("opening", &[]);
        d.until(is_cubes);
        let kd0 = d.kd0();
        let v2 = key::next_view(&key::next_view(&key::first_view(&kd0, 0), &d.commit().1), &d.prove().0);
        let own = d.vector(0, is_cubes).0;
        let mut other = d.vector(3, is_cubes).0;
        other[VALUES] = add(other[VALUES], 1);
        let mut tags = [[0; 32]; 4];
        for i in 1..3 {
            tags[i] = d.vector(i, is_cubes).1[0];
        }
        tags[3] = key::open_tag(&pair_of(&d, 3, 0), &kd0, STEP_CUBES, &v2, 3, 0, &other);
        if two {
            let at = interpolate(&[0, 3], &[&own, &other], point(2));
            tags[2] = key::open_tag(&pair_of(&d, 2, 0), &kd0, STEP_CUBES, &v2, 2, 0, &at);
        }
        let reply = d.ask(0, &Request::Key { vector: (3, other), tags });
        if two {
            assert!(matches!(reply, Ok(Reply::Vector { .. })));
        } else {
            assert_eq!(reply, Err(Abort::Tag));
        }
    }
}

// A missing pair key is flagged in the stored keys, and signing uses none in its place.

/// Bytes that signers send to party 2 in the first round of a session: those that open under the key of zeros, and
/// those that open under the signer's stored pair key.
#[cfg(feature = "cheat")]
fn signing_bytes(slow: bool) -> (usize, usize) {
    use nunatak_stateless::link;
    let lies: Vec<(usize, Lie)> = if slow { vec![(2, Lie::Silent(Step::Hello))] } else { Vec::new() };
    let mut d = Drive::new("key tags", &lies);
    d.run();
    let k0 = Keys::decode(d.stored[0].as_ref().unwrap()).unwrap();
    let approved = link::formatted(b"", b"message").unwrap();
    let (mut read, mut sealed) = (0, 0);
    for triple in [[0, 2, 3], [0, 3, 2], [2, 0, 3]] {
        let mut c = common::coordinator(&k0.pk, k0.kd, &approved, 1, 1, 0, 2, vec![triple]).unwrap();
        for (p, m) in c.requests() {
            if p == 2 {
                continue;
            }
            let mut signer = nunatak_stateless::party::Party::decode(d.stored[p].as_ref().unwrap()).unwrap();
            let (Ok(link::Request::Start(session, _)), Ok(bytes)) =
                (link::Request::decode(&m), signer.answer(&m, b"", b"message"))
            else {
                continue;
            };
            let v0 = session.first_view(&k0.kd, &nunatak_stateless::sign::mu(&k0.tr(), &session.message));
            let reply = link::Reply::decode(&bytes).unwrap();
            let keys = Keys::decode(d.stored[p].as_ref().unwrap()).unwrap();
            for l in 0..3 {
                if let (true, Some(x)) = (triple[l] == 2, &reply.out[l]) {
                    let opened = |k: &Key| link::decrypt_named(k, &keys.names[2], &v0, p, 2, x);
                    read += opened(&ZERO).map_or(0, |plain| plain.len());
                    sealed += opened(&keys.pair[2]).map_or(0, |plain| plain.len());
                }
            }
        }
    }
    (read, sealed)
}

#[cfg(feature = "cheat")]
#[test]
fn a_signer_sends_nothing_under_a_missing_pair_key() {
    assert_eq!(signing_bytes(true), (0, 0), "bytes for party 2 that anyone reads");
}

#[cfg(feature = "cheat")]
#[test]
fn twin_in_calm_no_signing_bytes_open_under_zeros() {
    let (read, sealed) = signing_bytes(false);
    assert!(read == 0 && sealed > 0, "{read} {sealed}");
}
