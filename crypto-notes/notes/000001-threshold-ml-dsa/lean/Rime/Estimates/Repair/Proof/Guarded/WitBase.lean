import Rime.Estimates.Proof.Guarded.WitBase
import Rime.Estimates.Repair.Proof.Guarded.Plan
import Rime.Proof.Figures.Samp
import Rime.Proof.Strict.WitBase
open Rime.Constants
noncomputable section
namespace Rime.Estimates.Repair.Strict.Wit
open Rime.Estimates.Strict Rime.Estimates.Strict.Wit
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open Rime.Strict.Wit (exists_out avoid small)
open scoped ENNReal
export Rime.Estimates.Strict.Wit (apart_from highOf)
theorem strings {V : ℕ} (h : Light V) (u : Fits (32 * V, 1) (V, 1)) (A : Mat) {X₀ : Strings}
    (h₀ : (gaussianSample (32 * V, 1) (V, 1) X₀).isSome) :
    ∃ X : Fin 256 → Strings, X 0 = X₀ ∧ (∀ k, (highOf V A (X k)).isSome) ∧ Injective fun k => highOf V A (X k) := by
  obtain ⟨X, z, s, i⟩ := apart_from (highOf V A) (x₀ := X₀) (by rwa [highOf, Option.isSome_map]) (fun l hl => by
    have n : (unif Strings).toOuterMeasure {X | highOf V A X = none} ≤ .ofReal void := by
      refine le_trans (le_of_eq ?_) (samp_none u.1)
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      simp only [highOf, Option.map_eq_none_iff]; rfl
    have := (avoid n (fun b => le_trans (le_of_eq (by simp only [highOf, Option.map_eq_some_iff]; rfl)) (h A b)) l).trans_lt
      (lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hl) _)) small)
    obtain ⟨X, hX⟩ := exists_out _ this
    simp only [Set.mem_ofPred_eq, not_forall] at hX
    obtain ⟨b, e, o⟩ := hX
    exact ⟨X, b, e, o⟩) 255 (by omega)
  exact ⟨fun k => X k.rev, (congrArg X (Fin.rev_zero 255)).trans z, fun k => s _, fun _ _ e => Fin.rev_injective (i e)⟩
end Rime.Estimates.Repair.Strict.Wit
