//! The stand-alone proof of a hidden ML-DSA signature.
pub mod code; pub mod field; pub mod instance; pub mod oracle; pub mod protocol; pub mod prover; pub mod relation; pub mod ring; pub mod setup; pub mod sumcheck; pub mod wallet;
use oracle::*;
use protocol::{run, View};
use prover::{Faults, Prover};
use relation::Statement;
use setup::Setup;

/// One attempt at a proof. The prover refuses an invalid witness, gives nothing on challenges that are not good, and verifies the proof before releasing it.
pub fn prove(st: &Setup, mu: &Statement, witness: &[u64], coins: &mut Coins) -> Result<Vec<u8>, Reject> { prove_with(st, mu, witness, coins, Faults::default()) }
pub fn prove_with(st: &Setup, mu: &Statement, witness: &[u64], coins: &mut Coins, faults: Faults) -> Result<Vec<u8>, Reject> {
    let (checked, oracle) = (!faults.unchecked, Oracle::default());
    if checked && st.instance.relation.clauses(witness, mu) != [true; 3] { return Err(Reject::Witness); }
    let mut ch = Channel::new(Source::Prover, &oracle, st.shape.number, &st.sid);
    ch.nonce_fault = faults.nonce;
    run(st, mu, &mut ch, Some(&mut Prover::new(st, witness, coins, faults)))?;
    if checked { verify(st, mu, &ch.proof)?; }
    Ok(ch.proof)
}
pub fn verify(st: &Setup, mu: &Statement, proof: &[u8]) -> Result<View, Reject> { verify_with(st, mu, proof, &Oracle::default()) }
pub fn verify_with(st: &Setup, mu: &Statement, proof: &[u8], oracle: &Oracle) -> Result<View, Reject> {
    run(st, mu, &mut Channel::new(Source::Proof(proof), oracle, st.shape.number, &st.sid), None)
}
/// The simulator of Theorem 5(b): a proof from the statement alone, and H with the opened leaf chains overwritten.
pub fn simulate(st: &Setup, mu: &Statement, coins: Coins) -> Result<(Vec<u8>, Oracle), Reject> {
    let oracle = Oracle::default();
    let mut ch = Channel::new(Source::Simulator(coins), &oracle, st.shape.number, &st.sid);
    let view = run(st, mu, &mut ch, None)?;
    Ok((ch.proof, Oracle { programmed: view.programmed.into_iter().collect(), ..Oracle::default() }))
}
