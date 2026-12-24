import Refine.Ogive.Proof.Recover.Load
/-! # The claims on descriptions, Check and Recover -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}

theorem recover_claims (hX : Computes φ) : KeyClaims φ :=
  ⟨identity_key_spec hX, fun f _ _ T team title keys h => describe_spec f T team title keys h, description_id_spec hX, group_spec hX,
    recover_spec hX⟩
end Refine.Ogive
