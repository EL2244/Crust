import Refine.Glaze.Proof.Listed.Bounds
/-! # Self-adjoint elements at the roots -/
noncomputable section
namespace Refine.Glaze.Listed
open Rust glaze Classical Finset
open _root_.Glaze _root_.Glaze.Proof

/-- The coefficient at a natural number. -/
def co (a : Elt) (k : ℕ) : ℝ := a (Fin.ofNat 256 k)
theorem co_val (a : Elt) (k : Fin 256) : co a k = a k := congrArg a (Fin.ext (Nat.mod_eq_of_lt k.isLt))
theorem co_back {a : Elt} (h : SelfAdjoint a) {t : ℕ} (h0 : 0 < t) (h1 : t < 256) : co a (256 - t) = -co a t := by
  have ne : Fin.ofNat 256 t ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this; omega
  rw [co, co, ← h _ ne]
  refine congrArg a (Fin.ext ?_)
  rw [Fin.val_neg, if_neg ne]
  simp; omega
/-- A sum over all places, for terms that are equal at t and 256 - t and zero at 128. -/
theorem halves (f : ℕ → ℝ) (h : ∀ t, 0 < t → t < 128 → f (256 - t) = f t) (z : f 128 = 0) :
    ∑ k ∈ range 256, f k = f 0 + 2 * ∑ t ∈ Ico 1 128, f t := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 128 by norm_num) (show 128 ≤ 256 by norm_num),
    sum_eq_sum_Ico_succ_bot (show 0 < 128 by norm_num), sum_eq_sum_Ico_succ_bot (show 128 < 256 by norm_num), z,
    ← sum_Ico_reflect f 1 (show 128 ≤ 256 + 1 by norm_num), sum_congr rfl fun t ht => h t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2]
  ring
theorem co_half {a : Elt} (h : SelfAdjoint a) : co a 128 = 0 := by
  have := co_back h (t := 128) (by norm_num) (by norm_num)
  norm_num at this; linarith
theorem squares {a : Elt} (h : SelfAdjoint a) : ∑ k, a k ^ 2 = a 0 ^ 2 + 2 * ∑ t ∈ Ico 1 128, co a t ^ 2 := by
  rw [← co_val a 0, Fin.val_zero, ← halves (fun t => co a t ^ 2) (fun t h0 h1 => by rw [co_back h h0 (by omega), neg_sq]) (by simp [co_half h]),
    ← Fin.sum_univ_eq_sum_range fun t => co a t ^ 2]
  simp only [co_val]
/-- Each root has a twin among the first 128. -/
theorem at_root (j : Fin 256) : ∃ z : ℕ, z < 128 ∧ ∀ {a : Elt}, SelfAdjoint a →
    (value a j).re = co a 0 + 2 * ∑ t ∈ Ico 1 128, co a t * Real.cos (Real.pi * t * (2 * z + 1) / 256) := by
  have re (k : ℕ) : (_root_.Glaze.root j ^ k).re = Real.cos (Real.pi * k * (2 * j + 1) / 256) := by
    rw [_root_.Glaze.root, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have e {a : Elt} (h : SelfAdjoint a) : (value a j).re = co a 0 + 2 * ∑ t ∈ Ico 1 128, co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256) := by
    have := halves (fun t => co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256)) (fun t h0 h1 => by
      rw [co_back h h0 (by omega), Nat.cast_sub (by omega), show Real.pi * ((256 : ℕ) - t) * (2 * j + 1) / 256 =
        (j : ℕ) * (2 * Real.pi) + (Real.pi - Real.pi * t * (2 * j + 1) / 256) by push_cast; ring, add_comm,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]; ring) (by simp [co_half h])
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at this
    rw [← this, value, Complex.re_sum, ← Fin.sum_univ_eq_sum_range fun t => co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256)]
    exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, re, co_val]
  by_cases c : j.val < 128
  · exact ⟨j, c, e⟩
  · refine ⟨255 - j, by omega, fun h => (e h).trans ?_⟩
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.cast_sub (by omega), show Real.pi * t * (2 * ((255 : ℕ) - j) + 1) / 256 =
      (t : ℕ) * (2 * Real.pi) - Real.pi * t * (2 * j + 1) / 256 by push_cast; ring, Real.cos_nat_mul_two_pi_sub]
/-- An element with real values is self-adjoint. -/
theorem adjoint_of_real {a : Elt} {f : Fin 256 → ℝ} (h : ∀ j, value a j = f j) : SelfAdjoint a := by
  let b : Elt := fun k => if k = 0 then a 0 else -a (-k)
  have star (j) : value b j = (starRingEnd ℂ) (value a j) := by
    unfold value
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => (b k : ℂ) * _root_.Glaze.root j ^ (k : ℕ)]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
    by_cases hk : k = 0
    · subst hk; simp [b]
    · have k0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
      have h1 : (-k).val + k.val = 256 := by have := k.2; rw [Fin.val_neg, if_neg hk]; omega
      have h2 : _root_.Glaze.root j ^ (-k).val * _root_.Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
      have h3 := conj_root_pow j k
      rw [show b (-k) = -a k by simp [b, hk]]
      push_cast
      linear_combination (-(a k : ℂ) * (starRingEnd ℂ) (_root_.Glaze.root j ^ k.val)) * h2 + ((a k : ℂ) * _root_.Glaze.root j ^ (-k).val) * h3
  have zero (j) : value (fun k => a k - b k) j = 0 := by
    have : value (fun k => a k - b k) j = value a j - value b j := by
      simp only [value, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
    rw [this, star, h, Complex.conj_ofReal, sub_self]
  have := avg_value_sq fun k => a k - b k
  simp only [zero, norm_zero, avg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_div] at this
  intro m hm
  have e := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (a k - b k)).1 this.symm m (mem_univ _)
  have : a m = b m := by rwa [sq_eq_zero_iff, sub_eq_zero] at e
  rw [this]; simp [b, hm]
/-- The integer values at the roots, against the real ones, for coefficients within e. -/
theorem atRoot_near (p : ℕ → ℤ) (A : ℕ → ℝ) (e : ℝ) (h : ∀ t < 128, |p t - A t| ≤ e) (z : ℕ) :
    |(atRoot p z : ℝ) - 2 ^ 48 * (A 0 + 2 * ∑ t ∈ Ico 1 128, A t * Real.cos (Real.pi * t * (2 * z + 1) / 256))| ≤
      19 * weight p + 2 ^ 48 * (255 * e) := by
  have one : |∑ t ∈ Ico 1 128, ((p t : ℝ) * cosine t z - 2 ^ 48 * (A t * Real.cos (Real.pi * t * (2 * z + 1) / 256)))| ≤
      ∑ t ∈ Ico 1 128, (19 * |(p t : ℝ)| + 2 ^ 48 * e) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => by
    have a := cos_err t z
    have b := h t (mem_Ico.1 ht).2
    have c := Real.abs_cos_le_one (Real.pi * t * (2 * z + 1) / 256)
    generalize Real.cos (Real.pi * t * (2 * z + 1) / 256) = y at a c ⊢
    rw [show (p t : ℝ) * cosine t z - 2 ^ 48 * (A t * y) = p t * (cosine t z - 2 ^ 48 * y) + 2 ^ 48 * ((p t - A t) * y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) c).trans b) (by norm_num))
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, abs_le] at one
  have a := abs_le.1 (h 0 (by norm_num))
  have b := abs_nonneg (p 0 : ℝ)
  rw [atRoot, weight, abs_le]
  push_cast
  simp only [nsmul_eq_mul] at one
  norm_num at one ⊢
  constructor <;> linarith [one.1, one.2, a.1, a.2]

end Refine.Glaze.Listed
