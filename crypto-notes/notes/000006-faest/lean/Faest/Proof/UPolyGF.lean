import Faest.Proof.UPoly
import Faest.Proof.GF
/-! `UPoly` for the Spec's coefficient-list operations over `GF n`. -/
namespace Faest
open UPoly Lean.Grind
variable {n : Nat}

theorem evalLow_addCoeffs (p q : List (GF n)) (x : GF n) :
    evalLow (addCoeffs p q) x = evalLow p x + evalLow q x := by
  induction p generalizing q with
  | nil => simp [addCoeffs]; grind
  | cons a p ih => cases q with
    | nil => simp [addCoeffs]; grind
    | cons b q => simp only [addCoeffs, evalLow_cons, ih]; grind

theorem length_addCoeffs (p q : List (GF n)) : (addCoeffs p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addCoeffs]
  | cons a p ih => cases q with
    | nil => simp [addCoeffs]
    | cons b q => simp only [addCoeffs, List.length_cons, ih]; omega

theorem getD_addCoeffs (p q : List (GF n)) (j : Nat) :
    (addCoeffs p q).getD j 0 = p.getD j 0 + q.getD j 0 := by
  induction p generalizing q j with
  | nil => simp [addCoeffs, GF.zero_add]
  | cons a p ih => cases q with
    | nil => simp [addCoeffs, GF.add_zero]
    | cons b q => cases j with
      | zero => simp [addCoeffs]
      | succ j => simpa [addCoeffs] using ih q j

theorem evalLow_mulCoeffs (p q : List (GF n)) (x : GF n) :
    evalLow (mulCoeffs p q) x = evalLow p x * evalLow q x := by
  induction p with
  | nil => simp [mulCoeffs]; grind
  | cons a p ih => cases p with
    | nil => simp only [mulCoeffs, evalLow_map_mul, evalLow_cons, evalLow_nil]; grind
    | cons b p =>
      rw [mulCoeffs, evalLow_addCoeffs, evalLow_map_mul, evalLow_cons, ih, evalLow_cons a]
      · grind
      · simp

theorem length_mulCoeffs {p q : List (GF n)} (hp : p ≠ []) (hq : q ≠ []) :
    (mulCoeffs p q).length + 1 = p.length + q.length := by
  have hq' := List.length_pos_iff.2 hq
  induction p with
  | nil => exact absurd rfl hp
  | cons a p ih => cases p with
    | nil => simp [mulCoeffs]; omega
    | cons b p =>
      have := ih (by simp)
      rw [mulCoeffs, length_addCoeffs]
      · simp only [List.length_cons, List.length_map] at *; omega
      · simp

section
variable [h : GF.IsField n]

theorem GF.roots_lt {p : List (GF n)} (hp : ∃ a ∈ p, a ≠ 0) {l : List (GF n)} (hl : l.Nodup)
    (hr : ∀ x ∈ l, evalLow p x = 0) : l.length < p.length := UPoly.roots_lt h.noZeroDiv hp hl hr

theorem GF.horner_roots_lt {p : List (GF n)} (hp : ∃ a ∈ p, a ≠ 0) {l : List (GF n)} (hl : l.Nodup)
    (hr : ∀ x ∈ l, Ctx.horner x p = 0) : l.length < p.length := roots_lt_high h.noZeroDiv hp hl hr

theorem GF.horner_solutions_lt {p : List (GF n)} (hp : ∃ a ∈ p.dropLast, a ≠ 0) (c : GF n)
    {l : List (GF n)} (hl : l.Nodup) (hr : ∀ x ∈ l, Ctx.horner x p = c) : l.length < p.length :=
  solutions_lt_high h.noZeroDiv hp c hl hr

end

end Faest
