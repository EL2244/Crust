import Glaze.Menu.Proof.Rule
import Glaze.Lasting.Proof.Lane

/-! # The forms of a lane fit its spare slots -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Menu

open Matrix
open Glaze.Lasting (root root_sq isSquare_mul_of_not ne_zero_of_not_isSquare)
open scoped Classical

variable {p n : ℕ} [Fact p.Prime] {ν : ZMod p}

theorem ne_two_of_not_isSquare (hν : ¬ IsSquare ν) : p ≠ 2 := fun e =>
  hν (FiniteField.isSquare_of_char_two (by rw [ZMod.ringChar_zmod_n, e]) ν)

theorem alpha_mem (hν : ¬ IsSquare ν) : 0 < alpha ν ∧ IsSquare (ν - (alpha ν : ZMod p) ^ 2) := by
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq p ν
  have ha : a ≠ 0 := fun e => hν ⟨b, by rw [← h, e]; ring⟩
  refine Nat.sInf_mem (s := {a : ℕ | 0 < a ∧ IsSquare (ν - (a : ZMod p) ^ 2)}) ⟨a.val, ZMod.val_pos.2 ha, b, ?_⟩
  rw [ZMod.natCast_zmod_val, ← h]
  ring

theorem alpha_beta (hν : ¬ IsSquare ν) : (alpha ν : ZMod p) ^ 2 + beta ν ^ 2 = ν := by
  rw [beta, root_sq hν (alpha_mem hν).2]
  ring

theorem turn_length : ∀ l : List (Form p n), (turn ν l).1.length + l.length % 2 = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
    have := turn_length l
    simp only [turn, List.length_cons]
    omega

theorem turn_sum (hν : ¬ IsSquare ν) (a : Form p n) : ∀ l : List (Form p n),
    ((turn ν l).1.map fun f => (f ⬝ᵥ a) ^ 2).sum + ν * ((turn ν l).2 ⬝ᵥ a) ^ 2 = ν * (l.map fun f => (f ⬝ᵥ a) ^ 2).sum
  | [] => by simp [turn]
  | [_] => by simp [turn]
  | x :: y :: l => by
    have h := turn_sum hν a l
    simp only [turn, List.map_cons, List.sum_cons, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination h + ((x ⬝ᵥ a) ^ 2 + (y ⬝ᵥ a) ^ 2) * alpha_beta hν

/-- Scaling by roots keeps the sum of squares. -/
theorem scaled_sum (hν : ¬ IsSquare ν) (a : Form p n) (l : List (ZMod p × Form p n)) :
    (((l.filter fun x => IsSquare x.1).map fun x => root x.1 • x.2).map fun f => (f ⬝ᵥ a) ^ 2).sum +
      ν * (((l.filter fun x => ¬ IsSquare x.1).map fun x => root (x.1 / ν) • x.2).map fun f => (f ⬝ᵥ a) ^ 2).sum =
      (l.map fun x => x.1 * (x.2 ⬝ᵥ a) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : IsSquare x.1
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, smul_dotProduct, smul_eq_mul, mul_pow, root_sq hν h]
      linear_combination ih
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h)]
      have h' : IsSquare (x.1 / ν) := by
        rw [div_eq_mul_inv]
        exact isSquare_mul_of_not h (by simpa using hν)
      have h0 := ne_zero_of_not_isSquare hν
      have e : ν * (x.1 / ν) = x.1 := by field_simp
      simp only [List.map_cons, List.sum_cons, smul_dotProduct, smul_eq_mul, mul_pow, root_sq hν h']
      linear_combination ih + (x.2 ⬝ᵥ a) ^ 2 * e

theorem sum_getD {α β : Type} [AddCommMonoid β] (g : α → β) (z : α) (hz : g z = 0) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → ∑ i : Fin n, g (l.getD i z) = (l.map g).sum
  | 0, l, h => by simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | n + 1, [], _ => by simp [hz]
  | n + 1, x :: l, h => by
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_getD g z hz n l (by simpa using h)]
    simp

theorem plain_add_odd (A : Quad p n) : (plain A).length + (odd ν A).length = (steps n A).length := by
  simp only [plain, odd, List.length_map, decide_not]
  exact (List.length_eq_length_filter_add _).symm

/-- The forms of factor 1, with the one that may keep the factor `ν`, number the rank. -/
theorem ones_length (hν : ¬ IsSquare ν) {A : Quad p n} (hA : A.IsSymm) :
    (ones ν A).length + (odd ν A).length % 2 = A.rank := by
  have h := turn_length (ν := ν) (odd ν A).reverse
  have h' := plain_add_odd (ν := ν) A
  rw [steps_length (ne_two_of_not_isSquare hν) hA] at h'
  rw [List.length_reverse] at h
  rw [ones, List.length_append]
  omega

theorem ones_le (hν : ¬ IsSquare ν) {A : Quad p n} (hA : A.IsSymm) : (ones ν A).length ≤ n := by
  have := ones_length hν hA
  have := rank_le_width A
  omega

theorem slots_sum (hν : ¬ IsSquare ν) {A : Quad p n} (hA : A.IsSymm) (a : Form p n) :
    ∑ s, weight ν s * (form ν A s ⬝ᵥ a) ^ 2 = a ⬝ᵥ A *ᵥ a := by
  have h1 := sum_getD (fun f : Form p n => (f ⬝ᵥ a) ^ 2) 0 (by simp) n (ones ν A) (ones_le hν hA)
  have h2 := turn_sum hν a (odd ν A).reverse
  have h3 := scaled_sum hν a (steps n A)
  rw [steps_sum (ne_two_of_not_isSquare hν) hA] at h3
  rw [List.map_reverse, List.sum_reverse] at h2
  rw [ones, List.map_append, List.sum_append] at h1
  rw [Fintype.sum_option]
  simp only [weight, form, one_mul]
  rw [ones, h1, ← h3]
  unfold plain odd at *
  linear_combination h2

theorem slotsClaim : SlotsClaim := fun _ _ _ _ _ hν hA => ⟨alpha_beta hν, ones_le hν hA, slots_sum hν hA⟩

end Glaze.Menu

end
