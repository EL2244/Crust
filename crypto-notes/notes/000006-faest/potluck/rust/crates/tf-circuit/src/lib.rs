//! FAEST's commitment phase and constraint polynomials, computed inside the MPC's black box, [`tf_mpc::Abb`].
//!
//! Between modules, a row of a `Shared` is one bit string or field element. Inside a module, data
//! is usually transposed so that a lane is one instance; [`tf_mpc`] explains these words. Nothing
//! here reveals a value, except under a fresh mask at a [round price](rounds::RoundPrice) above zero.
//!
//! See `docs/protocols/vole-commit.md` and `docs/protocols/constraint-circuit.md`.

mod aes;
mod aes_steps;
pub mod keccak;
pub mod owf;
pub mod quicksilver;
pub mod rounds;
mod tree;
pub mod vole;
