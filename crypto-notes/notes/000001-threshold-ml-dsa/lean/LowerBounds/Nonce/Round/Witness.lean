import LowerBounds.Nonce.Round.Proof.Bounds
/-! # Witness and controls

Gaussians are radial. The stock nonce often lies in the box and outside the ball, so the shape of the nonce matters. A fixed
nonce is radial and always passes, so the bound needs the domination that a plain reduction gives. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
noncomputable section
namespace LowerBounds.Nonce.Round.Witness
open Common Common.Gauss LowerBounds.Reductions Classical Finset Real
open scoped ENNReal

theorem gaussian_radial {s : ℝ} (hs : 0 < s) (o : Vec 5 ℤ) : Radial o (gaussian s o) := fun y y' h => by
  rw [gaussian, each_gauss_apply fun _ => hs.ne', each_gauss_apply fun _ => hs.ne']
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (exp_le_exp.2 (neg_le_neg ?_))
    (prod_nonneg fun _ _ => (theta_pos' hs.ne' _).le))
  rw [← sum_div, ← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Control: the stock nonce misses the ball inside the box with chance at least `1/4`. -/
theorem radial_needed : 1 / 4 ≤ missMass 245815 0 (boxInt 5 (-524287) 1048575) := by
  obtain ⟨S, h1, h2⟩ : ∃ S : Finset ℤ, #S = 1048183 ∧ ∀ x, x ∈ S → x.natAbs < 524288 - 196 :=
    ⟨Icc (-524091) 524091, (Int.card_Icc _ _).trans rfl, fun x hx => by have := mem_Icc.1 hx; omega⟩
  have big : 1 / 2 ≤ chance (boxInt 5 (-524287) 1048575) fun y => size y < 524288 - 196 := by
    rw [chance_eq, mean]
    refine le_trans ?_ (ENNReal.sum_le_tsum (Fintype.piFinset fun _ => S))
    rw [sum_congr rfl fun y hy => show _ = ((1048575 + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ (5 * 256) by
      have b := fun i => h2 _ (Fintype.mem_piFinset.1 hy i)
      rw [ind_pos ((size_lt_iff (by norm_num)).2 b), mul_one, boxInt_apply, if_pos fun i => by have := b i; omega],
      sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, h1, nsmul_eq_mul, ← ENNReal.inv_pow,
      ← div_eq_mul_inv]
    have n : (1048575 + 1) ^ (5 * 256) ≤ 1048183 ^ (5 * 256) * 2 := by decide +kernel
    generalize 5 * 256 = m at n
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm, mul_one_div,
      ENNReal.div_le_iff (by simp) (by simp)]
    exact_mod_cast n
  have split : (chance (boxInt 5 (-524287) 1048575) fun y => size y < 524288 - 196) ≤
      stockMass 245815 0 + missMass 245815 0 (boxInt 5 (-524287) 1048575) := by
    simp only [stockMass, missMass, chance_eq, ← mean_add]
    refine mean_mono _ fun y _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
    have z : size (y - y) ≤ 196 := by rw [sub_self, size_zero]; norm_num
    exact (Classical.em (Inside 245815 0 y)).imp (⟨y, ·, z⟩) (⟨y, ⟨z, h⟩, ·⟩)
  have small : stockMass 245815 0 ≤ 1 / 4 := (stockMass_le 0).2.trans (ENNReal.div_le_div_left (by norm_num) _)
  have h := big.trans (split.trans (add_le_add_left small _))
  have e : (1 / 2 : ℝ≥0∞) = 1 / 4 + 1 / 4 := by
    have := ENNReal.mul_div_mul_right (c := 2) 1 2 (by simp) (by simp)
    rw [← ENNReal.add_div, ← this]; norm_num
  rw [e] at h
  exact ENNReal.le_of_add_le_add_left (by simp) h

/-- The nonce is always zero, and the attempt shows it. -/
def still : Attempt Unit where
  view := .pure ()
  offset _ := 0
  nonce _ := .pure 0
  outcome _ y := .pure (if size y < 524288 - 196 then some y else none)
  fits _ y z h := by
    have := (PMF.mem_support_pure_iff _ _).1 h
    split_ifs at this with c
    cases this
    exact ⟨by rw [sub_self, size_zero]; norm_num, c⟩
/-- Control: the nonce is radial and the attempt always passes. It is dominated with `ε = 1`, where the bound says nothing. -/
theorem domination_needed : Radial (still.offset ()) (still.nonce ()) ∧ still.shows (fun _ _ => True) = 1 ∧
    still.Dominated 245815 0 1 := by
  refine ⟨fun y y' h => ?_, ?_, fun κ _ => le_add_left ((chance_eq _ _).trans_le (mean_ind_le_one _ _))⟩
  · by_cases e : y' = 0
    · have : y = 0 := funext fun i => by
        simp only [e, sqDist, still, sub_self, Pi.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sum_const_zero] at h
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ((single_le_sum (f := fun i => y i ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) (sq_nonneg _))
      rw [e, this]
    · exact (PMF.pure_apply_of_ne _ _ e).trans_le zero_le
  · simp only [Attempt.shows, chance_eq, mean_bind, mean_map, still, mean_pure, size_zero]
    exact ind_pos ⟨0, if_pos (by norm_num), trivial⟩

end LowerBounds.Nonce.Round.Witness
