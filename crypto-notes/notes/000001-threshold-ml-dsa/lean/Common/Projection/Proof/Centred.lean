import Common.Projection.Proof.Cases

/-! # Centred representatives, periodicity, and the weighted AM-GM step: with weights u_i^2/|u|^2 the product over
coordinates reduces to one coordinate at a time, with exponent s_i = max(1, b^2/u_i^2). -/

open scoped BigOperators Real

namespace Common.Projection

lemma cm_spec (Q : ℕ) (x : ℤ) : ∃ j : ℤ, x = cm Q x + j * Q := by
  unfold cm
  have h := Int.emod_add_mul_ediv x (Q : ℤ)
  split_ifs
  · exact ⟨x / Q, by linarith⟩
  · exact ⟨x / Q + 1, by linarith⟩

lemma cm_bound (Q : ℕ) (hQ : 0 < Q) (x : ℤ) : -(Q : ℤ) ≤ 2 * cm Q x ∧ 2 * cm Q x ≤ Q := by
  unfold cm
  have h0 : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg x (by exact_mod_cast hQ.ne')
  have h1 : x % (Q : ℤ) < Q := Int.emod_lt_of_pos x (by exact_mod_cast hQ)
  split_ifs with h <;> constructor <;> omega

lemma cm_abs (Q : ℕ) (hQ : 0 < Q) (x : ℤ) : 2 * |((cm Q x : ℤ) : ℝ)| ≤ Q := by
  have h := cm_bound Q hQ x
  have h1 : (-(Q : ℝ)) ≤ 2 * ((cm Q x : ℤ) : ℝ) := by exact_mod_cast h.1
  have h2 : 2 * ((cm Q x : ℤ) : ℝ) ≤ Q := by exact_mod_cast h.2
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le h2 (by linarith)

lemma cos_sq_add_int_mul_pi (t : ℝ) (k : ℤ) : Real.cos (t + k * π) ^ 2 = Real.cos t ^ 2 := by
  rw [Real.cos_sq, Real.cos_sq]
  have : 2 * (t + k * π) = 2 * t + k * (2 * π) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

lemma cos_sq_cm (Q : ℕ) (hQ : 0 < Q) (n x : ℤ) :
    Real.cos (π * n * x / Q) ^ 2 = Real.cos (π * n * (cm Q x : ℤ) / Q) ^ 2 := by
  obtain ⟨j, hj⟩ := cm_spec Q x
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  conv_lhs => rw [hj]
  have : π * n * (((cm Q x + j * Q : ℤ)) : ℝ) / Q = π * n * (cm Q x : ℤ) / Q + ((n * j : ℤ) : ℝ) * π := by
    push_cast; field_simp
  rw [this, cos_sq_add_int_mul_pi]

lemma theta_add_int_mul (a Q x : ℝ) (j : ℤ) : theta a Q (x + j * Q) = theta a Q x := by
  unfold theta
  conv_rhs => rw [← (Equiv.addRight j).tsum_eq]
  congr 1; funext k
  simp only [Equiv.coe_addRight, Int.cast_add]
  congr 2; ring

lemma theta_ge_cm {a : ℝ} (ha : 0 < a) (Q : ℕ) (hQ : 0 < Q) (w : ℤ) :
    Real.exp (-a * ((cm Q w : ℤ) : ℝ) ^ 2) ≤ theta a Q (w : ℝ) := by
  obtain ⟨j, hj⟩ := cm_spec Q w
  have hw : ((w : ℤ) : ℝ) = ((cm Q w : ℤ) : ℝ) + (j : ℝ) * (Q : ℝ) := by
    conv_lhs => rw [hj]
    push_cast; ring
  rw [hw, theta_add_int_mul]
  exact theta_ge a Q _ ha (by exact_mod_cast hQ)

/-- The exponent of a coordinate. -/
noncomputable def sOf (b u : ℝ) : ℝ := max 1 (b ^ 2 / u ^ 2)

/-- Weighted AM-GM over the nonzero coordinates. -/
lemma amgm_cos {ι : Type} [Fintype ι] (u θ : ι → ℝ) (b : ℝ) (hθ : ∀ i, u i = 0 → θ i = 0)
    (hN : 0 < ∑ i, u i ^ 2) (hb : b ^ 2 ≤ ∑ i, u i ^ 2) :
    ∏ i, Real.cos (θ i) ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0),
        u i ^ 2 / (∑ j, u j ^ 2) * (Real.cos (θ i) ^ 2) ^ sOf b (u i) := by
  set N := ∑ j, u j ^ 2 with hNdef
  set S := Finset.univ.filter (fun i => u i ≠ 0) with hS
  have hprod : ∏ i, Real.cos (θ i) ^ 2 = ∏ i ∈ S, Real.cos (θ i) ^ 2 := by
    rw [hS, Finset.prod_filter]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; rw [hθ i h]; simp
  have hwsum : ∑ i ∈ S, u i ^ 2 / N = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hN.ne']
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have hw : ∀ i ∈ S, 0 < u i ^ 2 / N := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    exact div_pos (lt_of_le_of_ne (sq_nonneg (u i)) (Ne.symm (pow_ne_zero 2 hi.2))) hN
  have hg := Real.geom_mean_le_arith_mean_weighted S (fun i => u i ^ 2 / N)
    (fun i => (Real.cos (θ i) ^ 2) ^ (u i ^ 2 / N)⁻¹) (fun i hi => (hw i hi).le) hwsum
    (fun i _ => Real.rpow_nonneg (sq_nonneg _) _)
  have hl : ∏ i ∈ S, ((Real.cos (θ i) ^ 2) ^ (u i ^ 2 / N)⁻¹) ^ (u i ^ 2 / N) =
      ∏ i ∈ S, Real.cos (θ i) ^ 2 :=
    Finset.prod_congr rfl (fun i hi => Real.rpow_inv_rpow (sq_nonneg _) (hw i hi).ne')
  rw [hprod, ← hl]
  refine hg.trans (Finset.sum_le_sum (fun i hi => ?_))
  apply mul_le_mul_of_nonneg_left _ (hw i hi).le
  have hu : u i ≠ 0 := by rw [hS, Finset.mem_filter] at hi; exact hi.2
  have hu2 : 0 < u i ^ 2 := lt_of_le_of_ne (sq_nonneg (u i)) (Ne.symm (pow_ne_zero 2 hu))
  apply Real.rpow_le_rpow_of_exponent_ge' (sq_nonneg _) (Real.cos_sq_le_one _)
    (by unfold sOf; exact le_trans zero_le_one (le_max_left _ _))
  unfold sOf
  rw [inv_div]
  apply max_le
  · rw [le_div_iff₀ hu2, one_mul]
    exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · exact div_le_div_of_nonneg_right hb hu2.le

end Common.Projection
