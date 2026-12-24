import Common.Ladder.Proof.PlantGap
import Common.Ladder.Proof.Samples
import Common.Ladder.Proof.Verify
import Common.Tools.Calls
/-! # Planting one target in all keys: real keys -/
noncomputable section
namespace Common.Ladder
open Classical Finset
open scoped BigOperators

theorem drawnKeys_eq {W : World} {N : ℕ} (χ : PMF Pair) (ω : ℕ) (B : ManyOnly W N) :
    drawnKeys χ ω B = ∑ τ, W.mlwe χ (toMlweAt χ ω B τ) + uniformKeys ω B := by
  rw [← samples W N χ (forgesAny (fun _ => True) ω B), uniformKeys, each_unif]
  exact (sub_add_cancel _ _).symm
theorem plantedKeys : PlantedKeys := by
  have all (W : World) (N ω : ℕ) (χ : PMF Pair) (B : ManyOnly W N) (hW : W.Consistent) :
      drawnKeys χ ω B ≤ ∑ τ, W.mlwe χ (toMlweAt χ ω B τ) + W.stmsis65 (toStmsisPlant B) + N * World.plantLoss W := by
    rw [drawnKeys_eq, add_assoc]
    exact add_le_add le_rfl (plantedAll W N ω B hW)
  refine ⟨all, fun N ω B => (all _ N ω _ B worlds.1.1).trans (add_le_add le_rfl ?_), fun W N ω χ B τ o n k hh h a t _ => ?_⟩
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left plantedSize.2.1 (Nat.cast_nonneg _)
  · exact (h _ _).bind fun _ => (Prog.Calls.accepts hh ..).bind (b := 0) fun _ => trivial
end Common.Ladder
