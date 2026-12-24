import Reshare.Proof.Mask
import Reshare.Witness.Shift

/-! On the plan of `Witness/Shift`: a reader with one place too many, and a mask that serves two runs. -/

namespace Reshare.Mask.Witness
open Shift Shift.Witness

/-- A reader of two places of the last sharing. -/
def beyond (_ : Table plan) (τ : List (Entry plan)) : Place plan :=
  if τ.length = 0 then (⟨3, by decide⟩, 0) else (⟨3, by decide⟩, 1)

/-- With one place more the transcript fixes the secret. -/
theorem beyond_fixes (s s' : ZMod 5) (ω ω' : Coins plan) (m m' o : Table plan)
    (h : transcript (beyond o) (view plan s ω m) 2 = transcript (beyond o) (view plan s' ω' m') 2) : s = s' := by
  simp only [transcript, beyond, List.length_nil, List.length_cons, if_true, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true, Nat.zero_add, Nat.one_ne_zero, if_false] at h
  have h1 : share plan s ω m 3 1 = share plan s' ω' m' 3 1 := congrArg (·.1.1) h.1
  have h0 : share plan s ω m 3 0 = share plan s' ω' m' 3 0 := congrArg (·.1.1) h.2
  have a := keeps _ _ plan s ω m 3 {0, 1} (by decide) (by decide)
  have b := keeps _ _ plan s' ω' m' 3 {0, 1} (by decide) (by decide)
  rw [Finset.sum_pair (by decide)] at a b
  rw [← a, ← b, h0, h1]

theorem weights : weight plan {0, 1} 1 = 4 ∧ weight plan {1, 2} 1 = 3 := by
  have e0 : (({0, 1} : Finset (Fin 3)).erase 1) = {0} := by decide
  have e2 : (({1, 2} : Finset (Fin 3)).erase 1) = {2} := by decide
  constructor
  · rw [weight, Lagrange.basis, e0, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [inv_mul_eq_iff_eq_mul₀ (by decide)]; decide
  · rw [weight, Lagrange.basis, e2, Finset.prod_singleton, Lagrange.basisDivisor]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [inv_mul_eq_iff_eq_mul₀ (by decide)]; decide

/-- If party 1 takes one mask for a run and for its retry among other dealers, the published values show its share. -/
theorem reused_shows (s : ZMod 5) (ω : Coins plan) (m : Table plan)
    (h : m ⟨0, by decide⟩ 1 = m ⟨1, by decide⟩ 1) :
    opened plan s ω m ⟨0, by decide⟩ 1 - opened plan s ω m ⟨1, by decide⟩ 1 = share plan s ω m 0 1 := by
  have d0 : plan.dealers 0 = {0, 1} := rfl
  have d1 : plan.dealers 1 = {1, 2} := rfl
  have s0 : plan.source 0 = 0 := rfl
  have s1 : plan.source 1 = 0 := rfl
  simp only [opened, d0, d1, s0, s1, weights.1, weights.2, h]
  rw [if_pos (by decide), if_pos (by decide)]
  ring

end Reshare.Mask.Witness
