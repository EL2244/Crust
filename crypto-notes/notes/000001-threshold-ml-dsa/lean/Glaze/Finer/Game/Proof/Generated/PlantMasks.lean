import Glaze.Finer.Game.Proof.Generated.PlantMasksRun
-- A copy of `Glaze.Game.Proof.Generated.PlantMasks` for cells of 11 bits and more signers.
/-! # The honest openings may be drawn from their two sums -/
noncomputable section
namespace Glaze.Game.Generated.Plant
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Masking

theorem masks : Masks := by
  intro Γ test C n Qr R R₀ D Q _ _ _ _
  rw [add_zero]
  refine Prog.Below.pr (Prog.Below.right _ fun X τ g u => ?_) _
  rw [mean_lawWith_seq, mean_lawWith_seq]
  have start : (patch C (fun _ => none, fun _ => 0)).on ({} : Mach Γ R) = {} :=
    congrArg (fun T => ({ board := { masks := T } } : Mach Γ R)) (funext fun _ => ite_self _)
  refine le_trans ?_ (Masking.under (test := test) (n := n) (Qr := Qr) (R₀ := R₀) (X := X) (g := g) (fun t a m u => ?_) (fun a m u h => ?_)
    (fun _ => mean_ind_le_one ..) D {} u (fun _ => (fun _ => none, fun _ => 0)) fun W =>
    .inr ⟨⟨fun _ h => (h rfl).elim, nofun, nofun, nofun, nofun, nofun, fun _ h => (h rfl).elim⟩, fun _ _ _ _ => rfl, fun _ _ _ h => (h rfl).elim⟩)
  · beta_reduce
    rw [start, mean_const]; rfl
  · rfl
  · obtain ⟨x, M, σ⟩ := a
    simp only [mean_lawWith_seq, lawWith_pure, mean_pure, Mach.Won, h, not_true, false_and, and_false, ind_false, mean_const]

end Glaze.Game.Generated.Plant
