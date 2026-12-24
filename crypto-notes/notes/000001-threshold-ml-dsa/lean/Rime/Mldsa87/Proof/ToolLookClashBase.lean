import Quantum.Proof.RangeDepthCountLeft
import Quantum.Proof.RangeDepthRotBase
import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
namespace Quantum.Deep.Looks.Clashing
open Classical Finset Function Quantum.Deep.Count
variable {B C V U A : Type} [Fintype B] [Fintype C] [Fintype V] [Fintype U] [Fintype A]

def heft (P : DB C V → Prop) (w : DB C V → ℂ) : ℝ := ∑ D, ‖cut P w D‖ ^ 2
theorem cut_sq {n : Type} (P : n → Prop) (w : n → ℂ) (i : n) : ‖cut P w i‖ ^ 2 = if P i then ‖w i‖ ^ 2 else 0 := by
  unfold cut; split <;> simp
theorem heft_true (w : DB C V → ℂ) : heft (fun _ => True) w = ∑ D, ‖w D‖ ^ 2 := by simp [heft, cut]
theorem heft_cover {P Q R : DB C V → Prop} (h : ∀ D, P D → Q D ∨ R D) (w : DB C V → ℂ) : heft P w ≤ heft Q w + heft R w := by
  simp only [heft, cut_sq, ← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have := h D; have := sq_nonneg ‖w D‖
  by_cases p : P D <;> by_cases q : Q D <;> by_cases r : R D <;> simp_all
theorem heft_parts {P Q R : DB C V → Prop} (h : ∀ D, Q D ∨ R D → P D) (d : ∀ D, R D → ¬ Q D) (w : DB C V → ℂ) :
    heft Q w + heft R w ≤ heft P w := by
  simp only [heft, cut_sq, ← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have := h D; have := d D; have := sq_nonneg ‖w D‖
  by_cases p : P D <;> by_cases q : Q D <;> by_cases r : R D <;> simp_all
theorem heft_mono {P Q : DB C V → Prop} (h : ∀ D, P D → Q D) (w : DB C V → ℂ) : heft P w ≤ heft Q w := by
  simp only [heft, cut_sq]
  refine sum_le_sum fun D _ => ?_
  have := h D; have := sq_nonneg ‖w D‖
  by_cases p : P D <;> by_cases q : Q D <;> simp_all
theorem size_sq (P : DB C V → Prop) (v : Real B C V U A → ℂ) :
    size P v ^ 2 = ∑ b, ∑ Γ, heft P fun D => v (b, D, Γ) := by
  rw [size, Rot.len_sq, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]; rfl
theorem len_sq_eq (v : Real B C V U A → ℂ) : len v ^ 2 = ∑ b, ∑ Γ, heft (fun _ => True) fun D => v (b, D, Γ) := by
  rw [← size_sq, size]; congr 2; funext i; simp [cut]
omit [Fintype C] in
theorem card_held [Nonempty V] (D : DB C V) (S : Finset C) : #{y | ∃ c ∈ S, D c = some y} ≤ #S := by
  refine le_trans (card_le_card fun y hy => ?_) (card_image_le (f := fun c => (D c).getD (Classical.arbitrary V)))
  obtain ⟨c, hc, e⟩ := (mem_filter.1 hy).2
  exact mem_image.2 ⟨c, hc, by simp [e]⟩
theorem add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

variable (x : C) (w : DB C V → ℂ)
def gap (D : DB C V) : ℂ := w D - tt V * ∑ y, w (update D x (some y))
omit [Fintype C] in
theorem opened_eq {D : DB C V} (h : D x ≠ none) : opened x w D = w D + tt V * gap x w (update D x none) := by
  simp only [opened, if_neg h, gap, update_idem, tt]
omit [Fintype C] in
theorem gap_ne {D : DB C V} (h : D x = none) (g : gap x w D ≠ 0) : ∃ o, w (update D x o) ≠ 0 := by
  by_contra n
  push Not at n
  have e := n none
  rw [← h, update_eq_self] at e
  exact g (by simp [gap, e, n])
theorem gap_sum [Nonempty V] : ∑ D, (if D x = none then ‖gap x w D‖ ^ 2 else 0) ≤ 2 * ∑ D, ‖w D‖ ^ 2 := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : ∑ D, ‖w D‖ ^ 2 = ∑ D, if D x = none then ‖w D‖ ^ 2 + ∑ y, ‖w (update D x (some y))‖ ^ 2 else 0 := by
    have s := sum_filled x fun D => ‖w D‖ ^ 2
    calc _ = ∑ D, ((if D x = none then ‖w D‖ ^ 2 else 0) + if D x = none then 0 else ‖w D‖ ^ 2) :=
          sum_congr rfl fun D _ => by split <;> simp
      _ = _ := by rw [sum_add_distrib, s, ← sum_add_distrib]; exact sum_congr rfl fun D _ => by split <;> simp
  rw [e, mul_sum]
  refine sum_le_sum fun D _ => ?_
  split
  · have c := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ fun y => w (update D x (some y))) 2).trans
      sq_sum_le_card_mul_sum_sq
    have a := add_sq_le (w D) (-(tt V * ∑ y, w (update D x (some y))))
    rw [← sub_eq_add_neg, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq] at a
    have := mul_le_mul_of_nonneg_left c (inv_nonneg.2 hV.le)
    rw [card_univ, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul] at this
    unfold gap; linarith
  · simp
theorem heft_opened [Nonempty V] {P : DB C V → Prop} {k : ℕ} (hP : ∀ D, P D → D x ≠ none)
    (hk : ∀ D o, D x = none → w (update D x o) ≠ 0 → #{y | P (update D x (some y))} ≤ k) :
    heft P (opened x w) ≤ 2 * heft P w + 4 * k / Fintype.card V * heft (fun _ => True) w := by
  let G (D : DB C V) : ℝ := if P D then (Fintype.card V : ℝ)⁻¹ * ‖gap x w (update D x none)‖ ^ 2 else 0
  have one : heft P (opened x w) ≤ 2 * heft P w + 2 * ∑ D, if D x = none then 0 else G D := by
    simp only [heft, cut_sq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun D _ => ?_
    by_cases p : P D
    · have a := add_sq_le (w D) (tt V * gap x w (update D x none))
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq] at a
      simpa only [G, p, if_true, if_neg (hP D p), opened_eq x w (hP D p)] using a
    · simp [G, p]
  have two : ∑ D, (if D x = none then 0 else G D) ≤ k / Fintype.card V * ∑ D, if D x = none then ‖gap x w D‖ ^ 2 else 0 := by
    rw [sum_filled, mul_sum]
    refine sum_le_sum fun D _ => ?_
    split_ifs with h
    · have e0 : update D x none = D := by rw [← h, update_eq_self]
      simp only [G, update_idem, e0]
      by_cases g : gap x w D = 0
      · simp [g]
      obtain ⟨o, ho⟩ := gap_ne x w h g
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk D o h ho) (by positivity)
    · simp
  have three := mul_le_mul_of_nonneg_left (gap_sum x w) (show (0 : ℝ) ≤ k / Fintype.card V by positivity)
  rw [heft_true]
  calc _ ≤ 2 * heft P w + 2 * (k / Fintype.card V * (2 * ∑ D, ‖w D‖ ^ 2)) := by linarith
    _ = _ := by ring
end Quantum.Deep.Looks.Clashing
