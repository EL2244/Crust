//! The two-layer aggregates of ML-DSA-65 signatures. Each module holds the calls of one form: those of a verifier, of a
//! prover of inner proofs, and of an aggregator. The feature "vector" turns on the verifier's unsafe kernels, which lie
//! outside the proofs.
#![forbid(unsafe_code)]
pub use aggregate_verify::{
    BadPairList, BadSignature, Check, Checked, Failure, Header, Id, KeyList, ListError, Message, Need,
    OpenError, PairList, PreHash, PublicKey, Refusal, Runner, Salt, Serial, Signers, TooLong,
};

/// The main form, on the module digest.
pub mod two_layer {
    #[cfg(feature = "cheat")]
    pub use aggregate_prove::api::Lie;
    pub use aggregate_prove::api::{
        Fault, InnerProof, ProveError, Prover, Signed,
        two_layer::{Aggregator, ParamSet as ParameterSet},
    };
    pub use aggregate_verify::two_layer::*;
}
/// The same on the ring digest.
pub mod ring {
    #[cfg(feature = "cheat")]
    pub use aggregate_prove_ring::api::Lie;
    pub use aggregate_prove_ring::api::{
        Fault, InnerProof, ProveError, Prover, Signed,
        two_layer::{Aggregator, ParamSet as ParameterSet},
    };
    pub use aggregate_verify::ring::*;
}
/// The tree, whose middle proofs merge.
pub mod tree {
    #[cfg(feature = "cheat")]
    pub use aggregate_prove_ring::api::Lie;
    pub use aggregate_prove_ring::api::{
        Fault, InnerProof, ProveError, Prover,
        tree::{Aggregator, MiddleProof, Order, ParamSet as ParameterSet},
    };
    pub use aggregate_verify::tree::*;
}
/// The form near category 3.
pub mod level3 {
    #[cfg(feature = "cheat")]
    pub use aggregate_prove_ring::api::Lie;
    pub use aggregate_prove_ring::api::{
        Fault, InnerProof, ProveError, Prover,
        level3::{Aggregator, ParamSet as ParameterSet},
    };
    pub use aggregate_verify::level3::*;
}
/// The form for unregistered keys.
pub mod any_keys {
    #[cfg(feature = "cheat")]
    pub use aggregate_prove_ring::api::Lie;
    pub use aggregate_prove_ring::api::{
        Fault, ProveError,
        any_keys::{Aggregator, InnerProof, NoProof, ParamSet as ParameterSet, Prover, Signed},
    };
    pub use aggregate_verify::any_keys::*;
}
