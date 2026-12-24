import Moulin.IdealSigner.Broken.Statement
import Moulin.Live.Proof.Figure
import Moulin.Correct.Main
import Moulin.Proof.Rates
/-! # The steep challenge on values, and the chance that one attempt shows the key -/
noncomputable section
namespace Moulin.IdealSigner.Broken
open Common Classical Finset
open scoped ENNReal

theorem steep_P (i) : ((steep i : ℤ) : Fp) = 0 := by
  unfold steep; split_ifs
  · rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  · exact Int.cast_zero
theorem mul_P (b : Poly) (k) : ((steep.mul b k : ℤ) : Fp) = 0 := by
  rw [Poly.mul, Int.cast_sum]
  refine sum_eq_zero fun e _ => ?_
  split_ifs <;> simp [steep_P]
/-- The test does not see the challenge. -/
theorem form_zero (u Γ : Poly) : ((linearForm steep u Γ : ℤ) : Fp) = 0 := by
  simp [linearForm, sides, steep_P, mul_P]
/-- The response sees 930,000. -/
theorem scale_steep (v : Vec 5 Fq) (i) : scale steep v i = 930000 * v i := by
  have one : ((steep 0 : ℤ) : Fq) = 930000 := by decide +kernel
  rw [scale, ringMul, sum_eq_single i.modNat]
  · rw [if_pos le_rfl, sub_self, one]; congr 2; exact finProdFinEquiv.apply_symm_apply i
  · intro e _ ne
    have : steep (i.modNat - e) = 0 := if_neg fun h => ne (sub_eq_zero.1 h).symm
    simp [this]
  · exact fun h => absurd (mem_univ _) h
theorem nearest_eq {z : Vec 5 Fq} {s : Vec 5 ℤ} (hs : size s ≤ 4) (h : ∀ i, ∃ y : ℤ, |y| < 465000 ∧ z i = y + 930000 * (s i : Fq)) :
    nearest z = s := funext fun i => by
  obtain ⟨y, hy, e⟩ := h i
  have a := abs_le.1 (size_le_iff_abs.1 hs i)
  have b := abs_lt.1 hy
  have : centred z i = y + 930000 * s i := by
    rw [centred, ZMod.valMinAbs_spec]
    refine ⟨by rw [e]; push_cast; rfl, ?_, ?_⟩ <;> simp only [q] <;> push_cast at a ⊢ <;> omega
  rw [nearest, this]; push_cast at a; omega

/-- The top digit of the noise is 1. -/
def Mid (u : Coin) : Prop := 2514429550063 ≤ (u.1 11).val ∧ (u.1 11).val < 14379542418763
theorem mid_range {u : Coin} (h : Mid u) : 2 ^ 42 ≤ u.E ∧ u.E ≤ 2 ^ 43 + 2 ^ 33 := by
  have a : ∑ i : Fin 11, 2 ^ (31 + i.val) * (if (u.1 i.castSucc).val < threshold (i.castLE (by decide)) then 1 else 0) ≤
      ∑ i : Fin 11, 2 ^ (31 + i.val) := sum_le_sum fun i _ => by split_ifs <;> simp
  have b : ∑ j, 2 ^ (j.val % 31) * (u.2 j).toNat ≤ ∑ j : Fin 124, 2 ^ (j.val % 31) := sum_le_sum fun j _ => by cases u.2 j <;> simp
  rw [show ∑ i : Fin 11, 2 ^ (31 + i.val) = 2 ^ 42 - 2 ^ 31 by decide +kernel] at a
  rw [show ∑ j : Fin 124, 2 ^ (j.val % 31) = 2 ^ 33 - 4 by decide +kernel] at b
  have c : (u.1 11).val < threshold 11 := h.2
  have d : ¬ (u.1 11).val < threshold 12 := not_lt.2 h.1
  simp only [Coin.E, if_pos c, if_neg d]
  omega
theorem accepts_mid {E : ℕ} (h : 2 ^ 42 ≤ E ∧ E ≤ 2 ^ 43 + 2 ^ 33) (r : Fp) : Accepts Row.small (E + r) r := by
  have hr : r.val < 16476570255361 := r.val_lt
  have v (n : ℕ) (hn : n ≤ E + r.val) (hn' : r.val ≤ n + 2 ^ 37) : ((E : Fp) + r - (n : Fp)).val = E + r.val - n := by
    rw [show (E : Fp) + r - n = (E + r.val - n : ℕ) by rw [Nat.cast_sub hn, Nat.cast_add, ZMod.natCast_zmod_val]]
    exact ZMod.val_cast_of_lt (by simp only [P]; omega)
  simp only [Accepts, Admitted]
  rw [v _ (by simp only [P]; omega) (by simp only [P]; omega), v _ (by omega) (by omega)]
  simp only [Row.small, P]
  omega
theorem mid_chance : 1 ≤ (6 : ℕ) * mean (unif Coin) fun u => ind (Mid u) := by
  have := Rates.box_lower (n := 12) (N := 2 ^ 46) (m := 6) (i := inferInstance) (fun k => if k = 11 then 2514429550063 else 0)
    (fun k => if k = 11 then 14379542418763 else 2 ^ 46) (fun k => by split_ifs <;> norm_num) (by decide +kernel)
  rw [mean_unif_prod]
  simp only [Mid, mean_const]
  refine this.trans (mul_le_mul_right (mean_mono _ fun Z _ => ind_mono fun h => ?_) _)
  simpa using h 11

/-- Some coefficient of the lifted nonce may reach 464,999. -/
def Long (β : Block) (d : Vec 5 ℤ) : Prop := ∃ k, (524092 : ℝ) ≤ Live.reach 5 59093 ((β.nonce 0).1 k) (d k)
open Live in
theorem long_chance : mean (unif Block) (fun β => mean (each (5 * 256) fun _ => Sampler.wide (20, 715 * 2 ^ 44)) fun d => ind (Long β d)) ≤
    .ofReal (1 / 2 ^ 7) := by
  have h0 : 0 ≤ √((1 : ℕ) * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation (20, 715 * 2 ^ 44) := mul_nonneg (Real.sqrt_nonneg _) deviation_pos.le
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
  have tail := tailBound_le (μ := 95 / 1000000) (e := 18970 / 10 ^ 7) (B := 11440) (s₀ := 59093) 7 (by norm_num) h0
    (summed_le (N := 1) (by norm_num) (by norm_num) (by norm_num)) le_rfl ((sourceBound_le fun n hn => by
      rw [hP]; simp only [mem_range] at hn; interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num).trans (by
      simp only [hP, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
      norm_num [Nat.choose])) (by have := Real.log_two_lt_d9; norm_num; linarith)
  refine le_trans (le_of_eq ?_) ((longTailWith 5 _ _ _ 524092 (95 / 1000000) 0 (by norm_num) (by norm_num) (sampledProxy 1 _)).trans
    (ENNReal.ofReal_le_ofReal tail))
  unfold longChanceWith drawnWith summed
  simp only [mean_bind', mean_pure', mean_map', Fin.sum_univ_one]
  exact mean_congr _ fun β _ => (Gauss.mean_each_coord (fun _ : Fin 1 => each (5 * 256) fun _ => Sampler.wide (20, 715 * 2 ^ 44)) 0
    fun d => ind (Long β d)).symm
theorem short {β : Block} {d : Vec 5 ℤ} (h : ¬ Long β d) (k) :
    ∃ y : ℤ, |y| < 465000 ∧ lift Size.small.lift₁ ((β.nonce 0).1 k : ℤ) (d k) = y := by
  obtain ⟨y, e, near⟩ := lift_sums 5 Size.small.lift₁ (by norm_num [Moulin.P, q, Size.lift₁]) Unit (fun _ => ((β.nonce 0).1 k : ℤ))
    (fun _ => d k) ((β.nonce 0).1 k) (by simp)
  refine ⟨y, ?_, by simpa using e⟩
  have hk := not_le.1 fun c => h ⟨k, c⟩
  have hP : (0 : ℝ) < P := by unfold P; positivity
  simp only [Fintype.card_unit, univ_unique, sum_singleton, Nat.cast_one] at near
  unfold Live.reach at hk
  generalize (((β.nonce 0).1 k : ℤ) : ℝ) = x at *
  have a := abs_sub_abs_le_abs_sub (y : ℝ) (x / (2 * (5 : ℕ)))
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (5 : ℕ))] at a
  have b : |x| * (1 + 1 / P) / (2 * (5 : ℕ)) = |x| / (2 * (5 : ℕ)) + |x| / (2 * (5 : ℕ) * P) := by field_simp
  have : |(y : ℝ)| < 465000 := by linarith
  exact_mod_cast this
/-- The noise has top digit 1 and the nonce is short, with chance at least 1/8. -/
theorem good_chance : 1 ≤ (8 : ℕ) * mean (unif (Block × (Fin 4 → Coin × Fp))) fun b =>
    mean (each 4 fun _ => Size.small.dither) fun d => ind (Mid (b.2 0).1 ∧ ¬ Long b.1 (d 0).1) := by
  set G := mean (unif (Block × (Fin 4 → Coin × Fp))) fun b =>
    mean (each 4 fun _ => Size.small.dither) fun d => ind (Mid (b.2 0).1 ∧ ¬ Long b.1 (d 0).1)
  have m : mean (unif (Block × (Fin 4 → Coin × Fp))) (fun b => ind (Mid (b.2 0).1)) = mean (unif Coin) fun u => ind (Mid u) := by
    rw [mean_unif_prod]; simp only [mean_const]
    rw [← mean_unif_congr (Fin.consEquiv fun _ : Fin 4 => Coin × Fp), mean_unif_prod, mean_unif_prod]
    simp [Fin.consEquiv]
  have l : mean (unif (Block × (Fin 4 → Coin × Fp))) (fun b => mean (each 4 fun _ => Size.small.dither) fun d => ind (Long b.1 (d 0).1)) ≤
      .ofReal (1 / 2 ^ 7) := by
    rw [mean_unif_prod]; simp only [mean_const]
    refine le_trans (le_of_eq (mean_congr _ fun β _ => ?_)) long_chance
    rw [Gauss.mean_each_coord (fun _ : Fin 4 => Size.small.dither) 0 fun d => ind (Long β d.1)]
    simp only [Size.dither, dither, mean_bind', mean_pure', mean_const]; rfl
  have s : mean (unif Coin) (fun u => ind (Mid u)) ≤ G + .ofReal (1 / 2 ^ 7) := by
    refine m.symm.trans_le (le_trans ?_ (add_le_add le_rfl l))
    rw [← mean_add]
    refine mean_mono _ fun b _ => ?_
    rw [← mean_add]
    exact le_mean _ fun d _ => (ind_mono fun h => (Classical.em _).symm.imp (fun c => ⟨h, c⟩) id).trans (ind_or_le ..)
  have f : G ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  have := ENNReal.toReal_mono (by finiteness) (mid_chance.trans (mul_le_mul_right s _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_add f ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top (by finiteness), ENNReal.toReal_mul]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at this ⊢
  push_cast at this ⊢; linarith
end Moulin.IdealSigner.Broken
