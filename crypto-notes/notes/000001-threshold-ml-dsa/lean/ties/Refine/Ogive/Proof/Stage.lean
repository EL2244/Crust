import Refine.Ogive.Proof.Stage.Release
import Refine.Ogive.Proof.Stage.Score
/-! # The calls of stage.rs -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

theorem stage_claims (hX : Computes φ) : StageClaims φ IsKeeper :=
  ⟨fun _ _ b h => score_spec hX h b, fun _ _ b h => release_spec hX h b, fun _ _ b h => reclaim_spec h b⟩
end Refine.Ogive
