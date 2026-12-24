import LowerBounds.Leak.Proof.ReuseGauss.Count
import LowerBounds.Leak.Proof.Standard
/-! The count of accepted pairs at the sizes of ML-DSA-65. -/
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory Real Common
open scoped ENNReal

theorem exp_neg_le (n : ℕ) : exp (-(n : ℝ)) ≤ (1 / 2.7) ^ n := by
  rw [exp_neg, ← exp_one_pow, one_div, inv_pow]
  gcongr
  linarith [exp_one_gt_d9]

theorem one_le_log_three : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 (by linarith [exp_one_lt_d9])

theorem mulBy_mulVec (c : Poly) (s : Vec 5 ℤ) (i : Fin (5 * 256)) :
    (mulBy c *ᵥ fun k => (s k : ℝ)) i = (scale c s i : ℤ) / 124000 := by
  have h : ∑ k, scale c (Pi.single k 1 : Vec 5 ℤ) i * s k = scale c s i := by
    simp only [scale_eq, coef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    simp [Pi.single_apply]
  rw [← h]
  simp only [mulVec, dotProduct, mulBy, Int.cast_sum, Int.cast_mul, Finset.sum_div, div_mul_eq_mul_div]

theorem mulBy_short {c : Poly} {s : Vec 5 ℤ} (hc : size (scale c s) ≤ 49 * 4) :
    (mulBy c *ᵥ fun k => (s k : ℝ)) ⬝ᵥ (mulBy c *ᵥ fun k => (s k : ℝ)) ≤ 0.06 ^ 2 := by
  have h (i : Fin (5 * 256)) :
      (mulBy c *ᵥ fun k => (s k : ℝ)) i * (mulBy c *ᵥ fun k => (s k : ℝ)) i ≤ (196 / 124000) ^ 2 := by
    have h1 : |scale c s i| ≤ 196 := by
      have := abs_le_size (scale c s) i
      omega
    have h2 : |((scale c s i : ℤ) : ℝ)| ≤ 196 := by exact_mod_cast h1
    rw [mulBy_mulVec, ← sq, div_pow, div_pow, ← sq_abs]
    gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  norm_num

theorem tail65 : tail 3 0.06 ≤ 1 / 2 ^ 100 := by
  have h : exp (-(log 3 - 3 * 0.06 ^ 2 / 2) ^ 2 / (2 * 0.06 ^ 2)) ≤ exp (-((100 : ℕ) : ℝ)) :=
    exp_le_exp.2 (by
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      nlinarith [one_le_log_three])
  have := h.trans (exp_neg_le 100)
  unfold tail
  norm_num at this ⊢
  linarith

theorem pos_of_count {Q : ℕ} {χ : ℝ} (hQ : 2 ^ 35 ≤ χ ^ 2 * Q) : (0 : ℝ) < Q := by
  by_contra h
  nlinarith [sq_nonneg χ]

theorem bound65 {Q : ℕ} {χ : ℝ} (hQ : 2 ^ 35 ≤ χ ^ 2 * Q) (hQ' : Q ≤ 2 ^ 64) :
    2 * (Fintype.card (Fin (5 * 256)) : ℝ) * exp (-χ ^ 2 / (8 * (1.01 * 124000 ^ 2 / (49 * Q)))) / (1 - tail 3 0.06) ^ Q ≤
      1 / 128 := by
  have hQ0 := pos_of_count hQ
  have hQ1 : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ'
  have ht := tail65
  have hε0 : 0 ≤ tail 3 0.06 := by unfold tail; positivity
  have hB := one_add_mul_le_pow (a := -tail 3 0.06) (by linarith [ht.trans (show (1 : ℝ) / 2 ^ 100 ≤ 1 by norm_num)]) Q
  have hq : (Q : ℝ) * tail 3 0.06 ≤ 2 ^ 64 * (1 / 2 ^ 100) := by gcongr
  have he : exp (-χ ^ 2 / (8 * (1.01 * 124000 ^ 2 / (49 * Q)))) ≤ exp (-((13 : ℕ) : ℝ)) := by
    refine exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity), show -((13 : ℕ) : ℝ) * (8 * (1.01 * 124000 ^ 2 / (49 * Q))) =
      -(13 * 8 * 1.01 * 124000 ^ 2 / 49) / Q by push_cast; field_simp, le_div_iff₀ hQ0]
    nlinarith
  have h13 := he.trans (exp_neg_le 13)
  rw [← sub_eq_add_neg] at hB
  rw [div_le_iff₀ (by linarith), Fintype.card_fin]
  generalize exp (-χ ^ 2 / (8 * (1.01 * 124000 ^ 2 / (49 * Q)))) = x at h13
  norm_num at h13 hq hB ⊢
  linarith

theorem seldom65 {Q : ℕ} {c₁ c₂ : Fin Q → Poly} {s : Vec 5 ℤ}
    (h : ∀ j, size (scale (c₁ j) s) ≤ 49 * 4 ∧ size (scale (c₂ j) s) ≤ 49 * 4) :
    Seldom 3 0.06 (fun j => mulBy (c₁ j)) (fun j => mulBy (c₂ j)) fun i => s i :=
  ⟨by norm_num, by norm_num, by linarith [one_le_log_three], tail65.trans_lt (by norm_num),
    fun j => ⟨mulBy_short (h j).1, mulBy_short (h j).2⟩⟩

set_option maxRecDepth 8000 in
theorem count65_holds : Count65 := by
  intro Q χ c₁ c₂ s C₁ C₂ h0 h1 hQ hQ' hc hs hd hG
  have hb {c : Poly} {τ : ℕ} (h : c ∈ Ball τ) : size (scale c s) ≤ τ * 4 :=
    (size_scale_ball h s).trans (Nat.mul_le_mul_left τ hs)
  have hs' := seldom65 (c₁ := c₁) (c₂ := c₂) (s := s) fun j => And.imp hb hb (hc j)
  clear hc
  have hQ0 := pos_of_count hQ
  refine (countScalar_holds _ _ Q χ C₁ C₂ s 3 0.06 _ h0 h1 hs' (by positivity) hd hG).trans ?_
  rw [show (1 / 128 : ℝ≥0∞) = ENNReal.ofReal (1 / 128) by simp]
  exact ENNReal.ofReal_le_ofReal (bound65 hQ hQ')

end LowerBounds.Leak.Gauss
