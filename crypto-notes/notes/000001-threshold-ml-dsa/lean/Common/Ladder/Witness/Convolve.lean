import Common.Ladder.Proof.Gaussians
import Common.Ladder.Proof.Nearest
/-! # The premises of deconvolution can be met, and each is needed -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function Real
open scoped ENNReal

/-- A Gaussian of width 3 around `1/2` meets the first form of the premises of `Deconvolution`, and `nine` the second. -/
def Met : Prop := Splits (gauss 3 (1 / 2)) ∧ Unimodal nine 0 ∧ ∀ x, classMass 9 nine x = 1 / 9
/-- Every sum of `nine` and an independent value is uniform modulo 9. So the uniform distribution on 16 consecutive
values is no such sum. -/
def NeedsUniform : Prop := (∀ ν x, classMass 9 (conv nine ν) x = 1 / 9) ∧ ∀ lo ν, interval lo 15 ≠ conv nine ν
/-- The uniform distribution on `0, .., 7` and `17`. -/
def gapped : PMF ℤ := (unif (Fin 9)).map fun v => if v = 8 then (17 : ℤ) else v.val
/-- `gapped` is uniform modulo 9 and is no such sum, so uniformity alone does not serve. -/
def NeedsShape : Prop := (∀ x, classMass 9 gapped x = 1 / 9) ∧ ∀ ν, gapped ≠ conv nine ν
/-- A Gaussian of width 1 is far from every such sum, so a lower limit on the width is needed. -/
def NeedsWidth : Prop := ∀ ν, 1 / 5 ≤ statDist (gauss 1 0) (conv nine ν)

theorem conv_nine_apply (p : PMF ℤ) (x : ℤ) : conv nine p x = 9⁻¹ * ∑ j : Fin 9, p (x + 4 - j.val) := by
  rw [conv_interval_apply]; simp
theorem classMass_nine (p : PMF ℤ) (x : ℤ) : classMass 9 p x = ∑' k : ℤ, p (x + 9 * k) := rfl
theorem classMass_conv (ν : PMF ℤ) (x : ℤ) : classMass 9 (conv nine ν) x = 1 / 9 := Ladder.classMass_conv (-4) 8 ν x
theorem interval_apply (lo : ℤ) (w : ℕ) (x : ℤ) :
    interval lo w x = if lo ≤ x ∧ x ≤ lo + w then ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [interval, pmf_map, PMF.map_apply, tsum_fintype]
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨(x - lo).toNat, by omega⟩ : Fin (w + 1)), if_pos (by simp; omega),
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    exact fun v hv => if_neg fun e => hv (Fin.ext (by simp; omega))
  · exact sum_eq_zero fun v _ => if_neg fun e => h (by have := v.2; omega)
theorem met : Met := by
  refine ⟨⟨logConcave_gauss (by norm_num) _, classMass_gauss_ne_zero (by norm_num) _ _⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun x => ?_⟩
  · simp only [nine, interval_apply]; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp only [nine, interval_apply]; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · have : conv nine (PMF.pure 0) = nine := by simp [conv_eq, PMF.pure_map]
    rw [← this, classMass_conv]
theorem needsUniform : NeedsUniform := ⟨classMass_conv, fun lo ν e => by
  have h := classMass_conv ν lo
  rw [← e, classMass_nine] at h
  have s := ENNReal.sum_le_tsum (f := fun k : ℤ => interval lo 15 (lo + 9 * k)) {0, 1}
  rw [h, sum_pair (by norm_num), interval_apply, interval_apply, if_pos (by omega), if_pos (by omega)] at s
  have := ENNReal.toReal_mono (by simp) s
  rw [ENNReal.toReal_add (by simp) (by simp)] at this
  norm_num at this⟩

theorem gapped_apply (x : ℤ) : gapped x = ∑ v : Fin 9, if x = (if v = 8 then (17 : ℤ) else v.val) then 9⁻¹ else 0 := by
  rw [gapped, PMF.map_apply, tsum_fintype]
  refine sum_congr rfl fun v _ => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
theorem needsShape : NeedsShape := by
  refine ⟨fun x => ?_, fun ν e => ?_⟩
  · have r : ∃ (r : Fin 9) (k : ℤ), x = (if r = 8 then (17 : ℤ) else r.val) + 9 * k := by
      have h0 := Int.emod_nonneg x (b := 9) (by norm_num); have h1 := Int.emod_lt_of_pos x (b := 9) (by norm_num)
      by_cases h : x % 9 = 8
      · exact ⟨8, x / 9 - 1, by simp; omega⟩
      · refine ⟨⟨(x % 9).toNat, by omega⟩, x / 9, ?_⟩
        rw [if_neg (by simp [Fin.ext_iff]; omega)]; simp; omega
    obtain ⟨r, k, rfl⟩ := r
    refine (classMass_add 9 gapped _ k).trans ?_
    rw [classMass_nine, tsum_eq_single 0]
    · rw [gapped_apply, sum_eq_single r (fun v _ hv => if_neg ?_) (by simp), if_pos (by simp), one_div]
      intro h; apply hv; revert h; revert r v; decide
    · intro j hj
      rw [gapped_apply]
      refine sum_eq_zero fun v _ => if_neg fun h => ?_
      have := r.2; have := v.2
      split_ifs at h with a b b <;> simp only [Fin.ext_iff] at * <;> omega
  · have z : ∀ x, gapped x = 0 → ∀ j : Fin 9, ν (x + 4 - j.val) = 0 := fun x h j => by
      rw [e, conv_nine_apply, mul_eq_zero, sum_eq_zero_iff] at h
      exact (h.resolve_left (by simp)) j (mem_univ j)
    have z8 := z 8 (by rw [gapped_apply]; simp [Fin.sum_univ_succ])
    have z1 := z (-1) (by rw [gapped_apply]; simp [Fin.sum_univ_succ])
    have : gapped 0 = 0 := by
      rw [e, conv_nine_apply, sum_eq_zero, mul_zero]
      intro j _
      refine Fin.cases (by simpa using z8 8) (fun j => ?_) j
      have := z1 j.castSucc
      convert this using 2; simp; ring
    rw [gapped_apply] at this
    simp [Fin.sum_univ_succ] at this

theorem conv_nine_le (ν : PMF ℤ) (x : ℤ) : conv nine ν x ≤ 1 / 9 := by
  rw [← classMass_conv ν x]
  simpa [classMass_nine] using ENNReal.le_tsum (f := fun k : ℤ => conv nine ν (x + 9 * k)) 0
theorem needsWidth : NeedsWidth := fun ν => by
  refine le_trans ?_ ((le_abs_self _).trans (abs_apply_sub_le _ _ 0))
  have a : (conv nine ν 0).toReal ≤ 1 / 9 := by
    have := ENNReal.toReal_mono (by simp) (conv_nine_le ν 0); simpa using this
  have hp := Gauss.pi_sq_gt
  have d : Gauss.delta 1 ≤ 1 / 9 := by
    have k := Gauss.delta_le_geom (s := 1) one_pos
    rw [one_pow, mul_one] at k
    have r : exp (-2 * π ^ 2) ≤ 1 / 20 := by
      rw [neg_mul, exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (2 * π ^ 2)])
    generalize exp (-2 * π ^ 2) = x at k r
    have : (1 - x)⁻¹ ≤ 20 / 19 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := mul_le_mul r this (inv_nonneg.2 (by linarith)) (by norm_num)
    linarith
  have s : √(2 * π) ≤ 2.6 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
  have t : Gauss.theta 1 0 ≤ 3 := by
    have := (Gauss.theta_mem one_pos le_rfl 0).2
    nlinarith [Gauss.delta_nonneg 1, sqrt_nonneg (2 * π)]
  have g : 1 / 3 ≤ (gauss 1 0 0).toReal := by
    rw [Gauss.gauss_apply_real one_ne_zero]
    simp only [Int.cast_zero, sub_zero, Gauss.rho]
    norm_num
    exact inv_anti₀ (Gauss.theta_pos one_pos 0) t |>.trans' (by norm_num)
  linarith
end Common.Ladder.Witness
