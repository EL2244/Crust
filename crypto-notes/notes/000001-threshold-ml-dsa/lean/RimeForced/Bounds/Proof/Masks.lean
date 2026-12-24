import Common.Tools.Mean
import RimeForced.Bounds.Statement.Masks
/-! # Masks give pairs: the proof -/
noncomputable section
namespace RimeForced.Bounds
open Common

theorem masksGivePairs : MasksGivePairs := by
  intro M B V _ _ _ _ run ζ
  suffices h : worldA run ζ = worldB run ζ from ⟨h, fun _ _ _ => by rw [h]⟩
  refine ext_mean fun g => ?_
  simp only [worldA, worldB, mean_bind']
  rw [← mean_unif_equiv (Equiv.addRight ζ) fun m => mean (unif B) fun b => mean (run (m, b) (m - ζ, b)) g]
  simp

end RimeForced.Bounds
