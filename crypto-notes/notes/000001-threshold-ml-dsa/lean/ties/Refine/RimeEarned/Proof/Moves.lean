import Refine.RimeEarned.Proof.Moves.Loops
/-! # The list of candidates -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem moves_spec (n : Usize) (h : n.val ≤ 4096) :
    pick.moves n ⦃ v => v.length = n.val ∧ ∀ a < n.val, ∀ i, (v.val[a]!).val.testBit i ↔ i ∈ moves[a]! ⦄ :=
  Sets.moves_spec Sets.moves_eq n h Sets.moves_length
end Refine.RimeEarned
