//! The prover's side of the opening's parameters.
//! It re-exports the trusted parameters of the `circuits` crate, so paths into this module reach both.
//! It adds the words that a prover sends to commit to an oracle: the cap of its tree, in the order of
//! specs/aggregate-inner-proof.md, section 9.
pub use circuits::boolean::opening::params::*;

/// Prover methods on `Params`. `Params` lives in the trusted `circuits` crate, so they come in this trait.
pub trait ParamsProve {
    /// Returns the cap of the oracle's tree for `queries` queries, as words in the order the prover sends
    /// them.
    fn commitment(&self, o: &crate::boolean::commit::ProverOracle, queries: usize) -> Vec<u64>;
}
impl ParamsProve for Params {
    fn commitment(&self, o: &crate::boolean::commit::ProverOracle, queries: usize) -> Vec<u64> {
        cap_in_sent_order(&o.cap(cap_bits(queries, o.shape().log_len())))
    }
}
