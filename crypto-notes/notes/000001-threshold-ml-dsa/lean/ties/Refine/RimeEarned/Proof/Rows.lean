import Refine.RimeEarned.Proof.Rows.Calls
import Refine.RimeEarned.Proof.Rows.Find
/-! # Rows, their numbers and their records -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem mask_blocks_spec (x : params.Row) : rows.mask_blocks x ⦃ r => r.val = 34 ⦄ := (spec_ok _).2 rfl
theorem matrix_seed_spec (x : params.Row) (rho) : rows.matrix_seed x rho ⦃ r => r = rho ⦄ := (spec_ok _).2 rfl
end Refine.RimeEarned
