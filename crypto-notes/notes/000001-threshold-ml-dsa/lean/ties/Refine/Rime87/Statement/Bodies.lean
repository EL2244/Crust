import Refine.Rime87.Statement.Outside
import Refine.Rime.Statement.Bodies
/-! # What hash.rs and the calls of ML-DSA compute

The instances keyed and hashed and the functions stock are those of Refine/Rime/Statement/Bodies. The sampler's tables use
num-bigint, which Rust/Gauss/Models reads as the integers. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
open Fips204
export Rime.Tie (keyed hashed)
/-- If X meets the laws at some functions and streams, then X with either group of bodies meets them at the standards', within the crate mldsa's bounds on loops. -/
def Bodies : Prop := ∀ (X : rime.Ext) (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ), Computes (X := X) φ O →
  Computes (X := keyed X) φ.stock (⟨O.shake256, O.shake128⟩ : Oracles φ.stock κ) ∧
    Computes (X := hashed X) φ (⟨Keccak.shake256, Keccak.shake128⟩ : Oracles φ κ)
end Rime.Mldsa87.MaskedForm.Tie
