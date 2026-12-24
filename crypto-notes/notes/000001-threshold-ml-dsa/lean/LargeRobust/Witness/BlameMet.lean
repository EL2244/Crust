import LargeRobust.Witness.Blame

/-! # The complaint and the candidates: the premises are met with content -/
noncomputable section
namespace LargeRobust.Witness
open SeedEngine Finset Function
open scoped Polynomial

/-- **The complaint is met and names a cheater.** There are two senders, and a MAC and a mark are the subkey. The honest sender meets the premise, the sum fails, and the test
holds for the corrupt sender alone. -/
theorem complaint_met : let mac (_ : Bool) (k : ℤ) := k; let mark (_ : Bool) (k : ℤ) := k; let own (_ : Bool) : ℤ := 5; let k := own
    let t (l : Bool) : ℤ := if l then 5 else 6; let m (_ : Bool) : ℤ := 5
    (∀ l ∉ ({false} : Set Bool), t l = mac l (own l) ∧ m l = mark l (own l) ∧ (mark l (own l) = mark l (k l) → own l = k l)) ∧ ∑ l, t l ≠ ∑ l, mac l (k l) ∧
    ∀ l, t l ≠ mac l (k l) ∧ m l = mark l (k l) ↔ l = false :=
  ⟨by rintro (_ | _) <;> simp, by simp, by rintro (_ | _) <;> simp⟩
/-- **The mark must fix the subkey.** With one mark for all subkeys, a receiver that shows another subkey has the test hold for an honest sender. -/
theorem complaint_needs_mark : let mac (k : ℤ) := k; let mark (_ : ℤ) := (); let own : ℤ := 5; let k : ℤ := 6; let t := mac own; let m := mark own
    t ≠ mac k ∧ m = mark k := ⟨by simp, rfl⟩
/-- **The bound on candidates is met with equality:** among four holders at `f = 1` and degree 2, a false polynomial meets two honest points and one corrupt point. -/
theorem candidates_met : ∃ (y : Fin 4 → ℚ) (P : ℚ[X]), let C : Finset (Fin 4) := {2}; let S : Finset (Fin 4) := {0, 1, 2}
    4 - 1 ≤ #S ∧ P.natDegree ≤ 2 ∧ (∀ j ∉ C, y j = (0 : ℚ[X]).eval ((counting 4).x j)) ∧ (∀ j ∈ S, y j = P.eval ((counting 4).x j)) ∧ P ≠ 0 ∧ #(S ∩ C) = 4 - 1 - 2 := by
  refine ⟨fun j => if j = 2 then 2 else 0, (.X - .C 1) * (.X - .C 2), by decide, ?_, fun j hj => by simpa using hj, ?_, ?_, by decide⟩
  · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C])
  · simp [counting]; norm_num
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

end LargeRobust.Witness
