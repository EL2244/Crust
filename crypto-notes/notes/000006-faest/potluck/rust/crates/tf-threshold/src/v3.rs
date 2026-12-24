//! Signing with unmodified FAEST v3, whose IV depends on the message.
//!
//! The MPC is the one that presigning uses, but it cannot start before the message is known. In
//! return nothing is stored, so no rule against reuse is needed, although a run must never be resumed
//! from a copy of memory. The box opens the proof and then the revealed nodes. Everything that it opens
//! is uniformly masked or can be computed from the signature.

use crate::codec::take_rows;
use crate::prover::{self, Coefficients, Proved};
use crate::session::{self, Purpose, Session};
use crate::{KeyShare, PartySet, Request, RoundPrice};
use faest::Variant;
use faest::challenge::LastHash;
use tf_core::guard::guarded_deep;
use tf_mpc::Abb;
use tf_net::{Error, Result, ensure};

/// Signs `message` and returns the verified signature. The whole `committee`, which has at least `t` key
/// holders, calls this with the same arguments.
///
/// A corrupt member may get the signature even if this fails, so calling it counts as signing.
pub fn sign(
    abb: &mut dyn Abb,
    key: &KeyShare,
    committee: PartySet,
    round_price: RoundPrice,
    message: &[u8],
) -> Result<Vec<u8>> {
    guarded_deep(|| sign_inner(abb, key, committee, round_price, message))
}

fn sign_inner(
    abb: &mut dyn Abb,
    key: &KeyShare,
    committee: PartySet,
    round_price: RoundPrice,
    message: &[u8],
) -> Result<Vec<u8>> {
    let public_key = key.public_key();
    let mu = public_key.mu(message);
    let signers = PartySet::new(key.holders().iter().filter(|&holder| committee.contains(holder)));
    let request = Request { round_price, ..Request::new(committee, signers, 1) };
    let session = Session::agree(abb.net(), key, &request, Purpose::SignV3(mu))?;
    let started = prover::start(abb, key, &session, 0, None)?;
    let Proved { public, nodes, a } = prover::prove(abb, key, &session, &started)?.remove(0);

    abb.net().meter().stage("finish");
    let a: Coefficients = take_rows(abb.open(&[&a])?.remove(0));
    let found = LastHash::new(Variant::V3, &public.chall2, &a, &mu).grind(&public_key.scheme.params);
    let (ctr, chall3) = found.ok_or(Error::Abort("no counter is valid"))?;
    session::compare(abb.net(), &chall3.to_bytes(), "agreement on the last challenge")?;
    let revealed = nodes.select_rows(chall3.revealed_nodes().iter().map(|node| node - 1));
    let revealed = abb.open(&[&revealed])?[0].to_elements();
    let signature = public.complete(public_key, &mu, a, ctr, chall3, revealed);
    ensure(public_key.verify(message, &signature), "verification of the signature")?;
    Ok(signature)
}
