//! Real batches on record, and the first two rounds of an attempt, for the plays on repeats and copies.
#![allow(dead_code)]
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::run::Rounds;
use gyre_helped::engine::{Relay, relay};
use gyre_helped::field::{Q, add};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::Handed;
use gyre_helped::hash::Digest;
use gyre_helped::key::{N1, N2, Public, SET};
use gyre_helped::pack::Geometry;
use gyre_helped::sign::{Signer, formatted};
use gyre_helped::wire::Abort;
use mldsa::Poly;

/// What the network records of a batch: for each round, the message to each helper and its reply.
pub struct Record {
    pub to: Vec<Vec<Vec<u8>>>,
    pub from: Vec<Vec<Vec<u8>>>,
}

/// Runs a batch to its end under an honest relay.
pub fn record(geo: &Geometry, helpers: &mut [&mut dyn Rounds], task: &[u8; 32]) -> Result<Record, Abort> {
    let (mut out, mut to) = (Record { to: Vec::new(), from: Vec::new() }, vec![task.to_vec(); geo.m]);
    loop {
        let replies: Vec<_> = std::thread::scope(|scope| {
            let runs: Vec<_> =
                helpers.iter_mut().zip(&to).map(|(h, m)| scope.spawn(move || h.round(geo, m))).collect();
            runs.into_iter().map(|r| r.join().unwrap()).collect()
        });
        let replies = replies.into_iter().collect::<Result<Vec<_>, _>>()?;
        let done = replies.iter().all(Vec::is_empty);
        let next = if done { None } else { Some(relay(geo, &replies)?) };
        out.to.push(to);
        out.from.push(replies);
        to = match next {
            None => return Ok(out),
            Some(Relay::All(m)) => vec![m; geo.m],
            Some(Relay::Each(m)) => m,
        };
    }
}

/// The coordinator's side of rounds 1 and 2.
pub struct Opened {
    pub session: Session,
    pub e: Vec<u32>,
    pub c_hat: Poly,
    /// The signers' messages of each round so far, and the digest under which they were padded.
    pub sent: Vec<Vec<Vec<u8>>>,
    pub chains: Vec<Digest>,
    pub psi: Vec<u32>,
    pub psi2: Vec<u32>,
}

/// The transform of the challenge that a session has fixed.
pub fn challenge_of(session: &Session) -> Poly {
    let mut c = mldsa::sample::challenge(SET, &session.c_tilde());
    mldsa::ring::ntt(&mut c);
    c
}

/// Rounds 1 and 2 on the approved message. The coordinator adds lie to its reply in round 1.
pub fn open(
    public: &Public,
    handed: &Handed,
    (place, lane): (usize, usize),
    signers: &mut [Signer],
    lie: &[u32],
) -> Result<Opened, Abort> {
    let (s, m) = (&handed.request.signers, formatted(b"", APPROVED).unwrap());
    let (mut session, one) = Session::open(public, handed, place, lane, &m)?;
    let (first, d1) = (round(signers, s, |p| p.round1_among(public, s, &m, &one))?, session.chain());
    let mut e = session.sum_one(&first)?;
    e.iter_mut().zip(lie).for_each(|(v, &by)| *v = add(*v, by));
    let two = session.claim_one(&e)?;
    let second = round(signers, s, |p| p.round2(public, &two))?;
    let (psi, psi2) = session.sum_two(public, &second)?;
    let (sent, chains) = (vec![first, second], vec![d1, session.chain()]);
    Ok(Opened { c_hat: challenge_of(&session), session, e, sent, chains, psi, psi2 })
}

/// Central claims for round 3, moved by a small shift. They pass the test under any key.
pub fn central(shift: u32) -> (Vec<u32>, Vec<u32>) {
    (vec![Q / 2 + shift; N1], vec![16 * 261888 + shift; N2])
}

/// Ends an attempt by round 3 on central claims.
pub fn end(public: &Public, handed: &Handed, opened: &mut Opened, signers: &mut [Signer]) {
    let three = opened.session.claim_two(public, &central(0).0, &central(0).1).unwrap().0;
    opened.sent.push(round(signers, &handed.request.signers, |p| p.round3(public, &three)).unwrap());
    opened.chains.push(opened.session.chain());
}
