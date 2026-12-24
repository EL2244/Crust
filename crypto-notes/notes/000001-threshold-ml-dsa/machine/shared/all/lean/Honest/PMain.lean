import Honest.POut
/-! An honest batch passes. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
theorem passes {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd) (nr : ¬ RareP R A ω key sd) : Passes R A ω key sd := by
  intro r i hi hr
  have h17 : r < 17 := by
    by_cases c : i ∈ R.S
    · rwa [stop_S H.pk c] at hr
    · rw [stop_N H.pk c] at hr; omega
  have t1 := at_take R A ω key sd (r := r) (by omega)
  have x : ((play R A ω key sd (r + 1)).tr i).getD r .nil = (tr R A ω key sd i).getD r .nil := by
    rw [← (at_take R A ω key sd (r := r + 1) h17).2.2 i, trD_take _ (Nat.lt_succ_self r)]
  dsimp only
  rw [x, form_eq H.pk, test_eq H.pk, send_eq H.pk, ← t1.1, ← t1.2.2 i]
  refine ⟨form H h17 hi, fun L e hL => ?_, ?_⟩
  · rw [rep_at R A ω key sd h17]; exact own H h17 e hL
  · rw [rep_at R A ω key sd h17]
    exact tests H nr h17
end E2E.Hon.P
