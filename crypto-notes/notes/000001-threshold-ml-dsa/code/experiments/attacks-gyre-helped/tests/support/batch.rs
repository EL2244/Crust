//! A coordinator that relays a real batch and may change each message, and the steps after a pass.
#![allow(dead_code)]
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::world::Keys;
use gyre_helped::engine::{Relay, Step, relay};
use gyre_helped::field::{add, mul};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, Request, Sender, collect};
use gyre_helped::hash::Digest;
use gyre_helped::key::{Public, poly_of};
use gyre_helped::pack::{Geometry, weights};
use gyre_helped::prepare::Preparer;
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{Signer, challenge, digits_of, formatted};
use gyre_helped::wire::{Abort, Reader, Writer};
use mldsa::ring::{intt, ntt, product};

/// The one message that the signers approve.
pub const APPROVED: &[u8] = b"one approved message";
/// Bits of a candidate, and candidates for the nonce. The bits of these candidates are the first shows of round 1,
/// and their range products the first shows of round 4.
pub const WIDTH: usize = 23;
pub const CANDIDATES: usize = 1292;

/// Each party takes its message, on a few threads.
pub fn each<P: Send, T: Send>(parties: &mut [P], work: impl Fn(usize, &mut P) -> T + Sync) -> Vec<T> {
    let size = parties.len().div_ceil(4);
    std::thread::scope(|scope| {
        let (work, mut jobs) = (&work, Vec::new());
        for (n, part) in parties.chunks_mut(size).enumerate() {
            let job = move || Vec::from_iter(part.iter_mut().enumerate().map(|(i, p)| work(n * size + i, p)));
            jobs.push(std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(scope, job).unwrap());
        }
        jobs.into_iter().flat_map(|job| job.join().unwrap()).collect()
    })
}

/// Lists of values as one message.
pub fn message(lists: &[&[u32]]) -> Vec<u8> {
    let mut w = Writer::new();
    lists.iter().for_each(|list| w.values(list));
    w.finish()
}

/// The lanes of a round, from its broadcast.
pub fn lanes_of(bytes: &[u8]) -> Vec<u32> {
    Reader::new(bytes).list(1 << 26).unwrap()
}

/// The lists of an opening, from its broadcast.
pub fn lists_of(bytes: &[u8]) -> Vec<Vec<u32>> {
    let mut r = Reader::new(bytes);
    (0..r.number(128).unwrap()).map(|_| r.list(64).unwrap()).collect()
}

/// The broadcast of an opening.
pub fn opening(lists: &[Vec<u32>]) -> Vec<u8> {
    let mut w = Writer::new();
    w.number(lists.len());
    lists.iter().for_each(|list| w.values(list));
    w.finish()
}

/// The values at the targets of the polynomial through the given values at the nodes.
pub fn through(nodes: &[u32], values: &[u32], targets: &[u32]) -> Vec<u32> {
    let sum = |row: &Vec<u32>| row.iter().zip(values).fold(0, |s, (&w, &v)| add(s, mul(w, v)));
    weights(nodes, targets).iter().map(sum).collect()
}

/// What a passed batch leaves: a sender at each helper, and the public values that the coordinator needs.
pub struct Passed {
    pub senders: Vec<Sender>,
    pub rid: Digest,
    pub shown: Vec<u8>,
}

/// A real batch at all helpers. Before each delivery the coordinator may change the message for each helper. It is
/// told the step that the messages serve and, for the lanes of the program, the number of the round from 1.
pub fn batch(
    keys: &Keys,
    number: u64,
    groups: usize,
    mut lie: impl FnMut(Step, usize, &mut Vec<Vec<u8>>),
) -> Result<Passed, String> {
    let public = &keys.public;
    let geo = Geometry::new(public.helpers(), public.corrupt(), public.lanes()).unwrap();
    let task: [u8; 32] = harness::seed::fixed("task", number);
    let helper = |a: usize| {
        let seed = harness::seed::fixed(&format!("helper {a}"), number);
        Preparer::for_key(public, keys.helpers[a].copy(), task, &seed, groups).unwrap()
    };
    let mut helpers: Vec<Preparer> = (0..geo.m).map(helper).collect();
    let (mut to, mut rounds) = (vec![task.to_vec(); geo.m], 0);
    loop {
        let step = helpers[0].step();
        rounds += (step == Step::Run) as usize;
        lie(step, rounds, &mut to);
        let replies: Result<Vec<_>, _> = each(&mut helpers, |a, h| h.round(&to[a])).into_iter().collect();
        let replies = replies.map_err(|e| format!("refused at {step:?} ({e:?})"))?;
        if step == Step::Last {
            break;
        }
        to = match relay(&geo, &replies).unwrap() {
            Relay::All(one) => vec![one; geo.m],
            Relay::Each(all) => all,
        };
    }
    let rid = helpers[0].rid();
    let (senders, shown): (Vec<_>, Vec<_>) = helpers.into_iter().map(|h| h.sender(public).unwrap()).unzip();
    Ok(Passed { senders, rid, shown: shown[0].clone() })
}

/// The hand-off of some groups by all helpers to the first T holders. The coordinator names the public part.
pub fn hand_off(
    public: &Public,
    senders: &mut [Sender],
    signers: &mut [Signer],
    (rid, shown): (&Digest, &[u8]),
    groups: &[u32],
) -> Result<Handed, Abort> {
    let t = public.threshold();
    let request = Request {
        groups: groups.to_vec(),
        signers: (0..t as u32).collect(),
        nonces: signers[..t].iter_mut().map(|s| s.nonce(&[1; 32]).unwrap()).collect(),
        level: public.level() as u32,
        senders: (0..senders.len() as u32).collect(),
    };
    let bytes = request.encode();
    let replies: Result<Vec<_>, _> = senders.iter_mut().map(|s| s.hand_off(public, &bytes)).collect();
    let handed = collect(public, rid, shown, &bytes, &replies?)?;
    for j in 0..t {
        signers[j].take(public, &handed.takes[j])?;
    }
    Ok(handed)
}

/// What the coordinator reads in rounds 1 and 2 of one attempt.
pub struct Opened {
    pub session: Session,
    pub w1: Vec<u32>,
    pub c_hat: [u32; 256],
    pub psi: Vec<u32>,
    pub psi2: Vec<u32>,
}

/// Rounds 1 and 2 on true claims.
pub fn two_rounds(
    public: &Public,
    handed: &Handed,
    signers: &mut [Signer],
    (place, lane): (usize, usize),
) -> Result<Opened, Abort> {
    let (s, m) = (&handed.request.signers, formatted(b"", APPROVED).unwrap());
    let (mut session, one) = Session::open(public, handed, place, lane, &m)?;
    let e = session.sum_one(&round(signers, s, |p| p.round1_among(public, s, &m, &one))?)?;
    let two = session.claim_one(&e)?;
    let (psi, psi2) = session.sum_two(public, &round(signers, s, |p| p.round2(public, &two))?)?;
    let w1 = w1_of(&handed.d_low[place][lane], &digits_of(&e));
    let c_hat = challenge(&public.mu(b"", APPROVED).unwrap(), &w1).1;
    Ok(Opened { session, w1, c_hat, psi, psi2 })
}

/// c v for the transform of c and a vector of polynomials.
pub fn times(c_hat: &[u32; 256], v: &[u32]) -> Vec<u32> {
    let one = |i: usize| {
        let mut p = poly_of(v, i);
        ntt(&mut p);
        p = product(c_hat, &p);
        intt(&mut p);
        p
    };
    (0..v.len() / 256).flat_map(one).collect()
}
