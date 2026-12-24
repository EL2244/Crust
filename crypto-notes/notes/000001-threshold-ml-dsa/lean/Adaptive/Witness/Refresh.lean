import Adaptive.Proof.Refresh
/-! The premise of balance carries weight, and the premises of the count can be met. -/
noncomputable section
namespace Adaptive.Refresh
open Classical Finset Common

/-- A sharing that shows the reader nothing. -/
def blind : Scheme Unit Unit Unit := ⟨PMF.pure, fun _ _ _ => 0, fun _ _ => ()⟩

theorem blind_total (E : ℕ) : blind.total E () = PMF.pure 0 := by
  induction E with
  | zero => rfl
  | succ E ih => simp [Scheme.total, blind] at ih ⊢; simp [ih, PMF.pure_map]; rfl

/-- Without balance the reader misses the key 1 for ever, although all views lie in one point. -/
theorem blind_misses (E : ℕ) : blind.miss 1 (fun _ => 1) univ E () = 1 := by
  simp [Scheme.miss, blind_total, PMF.toOuterMeasure_pure_apply]

/-- Ten pieces in `[-4, 4]` that sum to a key other than zero exist, with a refresh that moves them. -/
theorem pieces_exist : ∃ (piece : Fin 10 → Fin 10 → Fin 1280 → ℤ) (s : Fin 1280 → ℤ),
    s ≠ 0 ∧ (∀ σ x, ∑ j, piece σ j x = s x) ∧ (∀ σ j x, |piece σ j x| ≤ 4) ∧ piece 0 ≠ piece 1 := by
  refine ⟨fun σ j _ => if j = σ then 4 else 0, fun _ => 4, fun h => ?_, fun σ x => by simp, fun σ j x => ?_, fun h => ?_⟩
  · simpa using congrFun h 0
  · dsimp only; split_ifs <;> simp
  · simpa using congrFun (congrFun h 0) 0

end Adaptive.Refresh
