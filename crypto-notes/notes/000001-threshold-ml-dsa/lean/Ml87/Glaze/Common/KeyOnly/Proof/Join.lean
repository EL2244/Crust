import Ml87.Glaze.Common.KeyOnly.Proof.Strict
-- A copy of `Common.KeyOnly.Proof.Join`, cut to what is used here, with no constant changed.
/-! # Two facts on laws of programs with a random oracle -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {F : Signer} {C : Caps} {χ : PMF Pair} (A : Forger F)
  {good : Key → Prop} {κ : ℝ}

theorem law_top (p : P Prop) : law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
theorem fixed_false (g : Bytes → Out) : fixed (V := fun _ => Out) g (pure False) True = 0 :=
  (pure_true False).trans (ind_neg not_false)
end Common.KeyOnly
