//! What a corrupt holder and the coordinator read from the holder's own lock.
use crate::dealer::round;
use gyre_helped::extension::F11;
use gyre_helped::field::Q;
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, place_of};
use gyre_helped::key::{HolderKey, N1, N2, Public, inner, vector};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{Signer, challenge, digits_of, draw, formatted};
use gyre_helped::wire::Abort;
use mldsa::Poly;

/// The one message that the signers approve.
pub const APPROVED: &[u8] = b"one approved message";

/// One attempt, as the adversary sees it.
pub struct Read {
    /// The transform of the challenge.
    pub c_hat: Poly,
    /// V - P(c), for the V that rounds 1 and 2 showed. On true keys it is V0 + c * Sigma.
    pub seen: Vec<F11>,
    /// The lock less the holder's own term and less <K, V - P(c)>. On true keys it is zero.
    pub excess: F11,
}

/// a - b, place by place.
pub fn less(a: &[F11], b: &[F11]) -> Vec<F11> {
    a.iter().zip(b).map(|(x, y)| x.minus(*y)).collect()
}

/// Runs one attempt on the approved message. Rounds 1 and 2 run on true replies, and the coordinator then claims
/// central values, which pass the test under any key, so that round 3 runs. data(j) gives the public data as the
/// build of signer j holds them.
pub fn read_with<'a>(
    public: &Public,
    handed: &Handed,
    (place, lane): (usize, usize),
    signers: &mut [Signer],
    corrupt: &HolderKey,
    data: impl Fn(usize) -> &'a Public,
) -> Result<Read, Abort> {
    let (s, m) = (&handed.request.signers, formatted(b"", APPROVED).unwrap());
    let (mut session, one) = Session::open(public, handed, place, lane, &m)?;
    let e = session.sum_one(&round(signers, s, |p| p.round1_among(data(p.me()), s, &m, &one))?)?;
    let two = session.claim_one(&e)?;
    let w1 = w1_of(&handed.d_low[place][lane], &digits_of(&e));
    let c_hat = challenge(&public.mu(b"", APPROVED).unwrap(), &w1).1;
    let replies = round(signers, s, |p| p.round2(data(p.me()), &two))?;
    let (psi, psi2) = session.sum_two(public, &replies)?;
    let (claim, claim2) = (vec![Q / 2; N1], vec![16 * 261888; N2]);
    let three = session.claim_two(public, &claim, &claim2)?.0;
    let locks = session.locks(&round(signers, s, |p| p.round3(data(p.me()), &three))?)?.1;
    let me = corrupt.me();
    let (shown, claimed) = (vector(&e, &psi, &psi2), vector(&e, &claim, &claim2));
    let seed = draw(&corrupt.holders()[me], &session.chain(), me as u32);
    let excess = locks[place_of(s, me as u32)].minus(seed).plus(inner(corrupt.k(), &less(&claimed, &shown)));
    Ok(Read { c_hat, seen: less(&shown, &public.public_part(&c_hat)), excess })
}

/// The same, with all signers on the crate's build.
pub fn read(
    public: &Public,
    handed: &Handed,
    at: (usize, usize),
    signers: &mut [Signer],
    corrupt: &HolderKey,
) -> Result<Read, Abort> {
    read_with(public, handed, at, signers, corrupt, |_| public)
}
