import Graupel.Proof.BindSlot
import Graupel.Proof.KeepNoiseIdeal
import Graupel.Proof.KeepNoiseWave
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsSlots
open Common Common.Gauss
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Real
open Graupel.Proof.Keep.Noise (wave dual dual_pos wave_pos mean_sum_cos theta_near one_le_theta)
open scoped ENNReal

theorem sum_characters (t t' : ℤ) : ∑ j : ZP × ZP, cos (2 * π * ((j.1.val * t + j.2.val * t' : ℤ) / 769)) =
    if (t : ZP) = 0 ∧ (t' : ZP) = 0 then 769 ^ 2 else 0 := by
  have e (j : ZP × ZP) : cos (2 * π * ((j.1.val * t + j.2.val * t' : ℤ) / 769)) =
      (ZMod.stdAddChar (j.1 * (t : ZP)) * ZMod.stdAddChar (j.2 * (t' : ZP))).re := by
    rw [← AddChar.map_add_eq_mul, show j.1 * t + j.2 * t' = ((j.1.val * t + j.2.val * t' : ℤ) : ZP) by simp, ZMod.stdAddChar_coe,
      ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  rw [sum_congr rfl fun j _ => e j, ← Complex.re_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  by_cases a : (t : ZP) = 0 <;> by_cases b : (t' : ZP) = 0 <;> simp [a, b]
  norm_num
def freq (j : ZP × ZP) (a : Fin 4) : ℤ := j.1.val * weight 0 a + j.2.val * weight 1 a
theorem block_le {s : ℝ} (hs : 0 < s) (c : Fin 2 → ZP) :
    769 ^ 2 * ((each 4 fun _ => gauss s).map mu) c ≤ .ofReal (∑ j, ∏ a, wave s (freq j a / 769)) := by
  let θ (j : ZP × ZP) : ℝ := -(2 * π * ((j.1.val * (c 0).val + j.2.val * (c 1).val : ℤ) / 769))
  have pos (j) : 0 ≤ ∏ a, wave s (freq j a / 769) := prod_nonneg fun _ _ => (wave_pos hs _).le
  have card : ∑ _j : ZP × ZP, (1 : ℝ) = 769 ^ 2 := by simp; norm_num
  have top : (mean (each 4 fun _ => gauss s) fun z => ∑ j, .ofReal (1 + cos (θ j + 2 * π * ∑ a, (freq j a / 769 : ℝ) * z a))) ≤
      769 ^ 2 + .ofReal (∑ j, ∏ a, wave s (freq j a / 769)) := by
    simp only [mean_sum, mean_sum_cos hs]
    refine (sum_le_sum fun j _ => ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_of_le_one_left (pos j) (cos_le_one _)) 1)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => add_nonneg zero_le_one (pos j), sum_add_distrib, card,
      ENNReal.ofReal_add (by norm_num) (sum_nonneg fun j _ => pos j)]
    simp
  refine (ENNReal.add_le_add_iff_left (a := 769 ^ 2) (by simp)).1 (le_of_eq_of_le ?_ top)
  have point : (each 4 fun _ => gauss s).map mu c = mean (each 4 fun _ => gauss s) fun z => ind (mu z = c) := by
    rw [PMF.map_apply, mean]; exact tsum_congr fun z => by simp [ind, eq_comm]
  rw [point, ← mean_mul]
  refine ((congrArg (· + _) (mean_const ..)).symm.trans (mean_add ..).symm).trans (congrArg _ (funext fun z => ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by linarith [neg_one_le_cos (θ j + 2 * π * ∑ a, (freq j a / 769 : ℝ) * z a)],
    sum_add_distrib, card, sum_congr rfl fun j _ => congrArg cos (show θ j + 2 * π * ∑ a, (freq j a / 769 : ℝ) * z a =
      2 * π * ((j.1.val * (∑ a, weight 0 a * z a - (c 0).val) + j.2.val * (∑ a, weight 1 a * z a - (c 1).val) : ℤ) / 769) by
        simp only [θ, freq, Fin.sum_univ_four]; push_cast; ring), sum_characters]
  have iff : mu z = c ↔ ((∑ a, weight 0 a * z a - (c 0).val : ℤ) : ZP) = 0 ∧ ((∑ a, weight 1 a * z a - (c 1).val : ℤ) : ZP) = 0 := by
    simp only [funext_iff, Fin.forall_fin_two, mu, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  simp only [← iff]
  by_cases h : mu z = c <;> simp [h, ind]
  rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]; simp

theorem wave_wide {y : ℝ} (h : |y| ≤ 1 / 2) : wave 284.3 y ≤ exp (0.71 - 1595400 * y ^ 2) := by
  have d : 0 < dual 284.3 := dual_pos (by norm_num)
  have e : 1 / (2 * dual 284.3 ^ 2) = 2 * π ^ 2 * 284.3 ^ 2 := by rw [dual]; field_simp
  have big : 1595400 ≤ 1 / (2 * dual 284.3 ^ 2) := by rw [e]; linarith [pi_sq_gt]
  have c : (2.03 : ℝ) ≤ exp 0.71 := le_trans (by simp [sum_range_succ, Nat.factorial]; norm_num) (sum_le_exp_of_nonneg (by norm_num) 5)
  refine (div_le_self (theta_pos d _).le (one_le_theta d)).trans ((theta_near d ?_ h).trans ?_)
  · rw [le_one_div (by norm_num) (by positivity)] at big; linarith
  · rw [sub_eq_add_neg, exp_add, Gauss.rho]
    refine mul_le_mul c (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le
    rw [div_eq_mul_one_div]; nlinarith [sq_nonneg y]
def column : Fin 4 → Zeta5 := ![![9, 0, 25, 25], ![-25, -16, 0, -25], ![25, 25, 9, 0], ![0, -25, -25, -16]]
theorem far {j : ZP × ZP} (h : j ≠ 0) (c : Zeta5) (hc : ∀ a, (c a : ZP) = freq j a) : 769 ^ 2 ≤ 1506 * ∑ a, c a ^ 2 := by
  by_contra short
  have zero (b : Fin 4) : ∑ a, column b a * c a = 0 := by
    by_contra ne
    have dv : (769 : ℤ) ∣ ∑ a, column b a * c a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 769).1 (by
      have k := (by decide +kernel : ∀ b i, ∑ a, (column b a : ZP) * weight i a = 0) b
      simp only [Int.cast_sum, Int.cast_mul, hc, freq, Int.cast_add, mul_add, sum_add_distrib, mul_left_comm (column b _ : ZP),
        ← mul_sum, k, mul_zero, add_zero])
    have low := pow_le_pow_left₀ (by norm_num) (Int.le_of_dvd (abs_pos.2 ne) ((dvd_abs ..).2 dv)) 2
    have := (sum_mul_sq_le_sq_mul_sq univ (column b) c).trans (mul_le_mul_of_nonneg_right
      ((by decide +kernel : ∀ b, ∑ a, column b a ^ 2 ≤ 1506) b) (sum_nonneg fun _ _ => sq_nonneg _))
    rw [sq_abs] at low; omega
  have z0 := zero 0
  have z1 := zero 1
  have z2 := zero 2
  have z3 := zero 3
  simp only [column, Fin.sum_univ_four, Matrix.cons_val] at z0 z1 z2 z3
  have e0 := hc 0
  have e1 := hc 1
  rw [show c 0 = 0 by linarith] at e0
  rw [show c 1 = 0 by linarith] at e1
  simp only [freq, weight, Matrix.cons_val, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_ofNat,
    Int.cast_zero] at e0 e1
  have det : (68641 : ZP) ≠ 0 := by decide +kernel
  exact h (Prod.ext (mul_left_cancel₀ det (by simp only [Prod.fst_zero]; linear_combination 128 * e0 - 569 * e1))
    (mul_left_cancel₀ det (by simp only [Prod.snd_zero]; linear_combination 215 * e1 - 169 * e0)))
theorem waves_small {j : ZP × ZP} (h : j ≠ 0) : ∏ a, wave 284.3 (freq j a / 769) ≤ exp (-1056.5) := by
  let c (a : Fin 4) : ℤ := ((freq j a : ℤ) : ZP).valMinAbs
  have size : ((769 : ℝ)) ^ 2 ≤ 1506 * ∑ a, (c a : ℝ) ^ 2 := by exact_mod_cast far h c fun a => ZMod.coe_valMinAbs _
  refine (prod_le_prod₀ (fun _ _ => (wave_pos (by norm_num) _).le) (g := fun a => exp (0.71 - 1595400 * (c a / 769) ^ 2))
    fun a _ => ?_).trans ?_
  · obtain ⟨m, hm⟩ : (769 : ℤ) ∣ freq j a - c a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 769).1 (by simp [c])
    have e : (freq j a / 769 : ℝ) = c a / 769 + m := by
      have := congrArg (Int.cast (R := ℝ)) hm
      push_cast at this; linarith
    refine le_of_eq_of_le (b := wave 284.3 (c a / 769)) (by rw [e, wave, wave, theta_add_int]) (wave_wide ?_)
    have : ((c a).natAbs : ℝ) ≤ 384 := by exact_mod_cast ZMod.natAbs_valMinAbs_le (n := 769) _
    rw [abs_div, ← Int.cast_abs, ← Nat.cast_natAbs, abs_of_pos (by norm_num), div_le_iff₀ (by norm_num)]; linarith
  · rw [← exp_sum, exp_le_exp]
    simp only [Fin.sum_univ_four, div_pow] at size ⊢
    linarith
set_option linter.constructorNameAsVariable false in
theorem block_near (c : Fin 2 → ZP) :
    ((each 4 fun _ => gauss 284.3).map mu) c ≤ .ofReal (1 + 769 ^ 2 * exp (-1056.5)) * unif (Fin 2 → ZP) c := by
  have u : unif (Fin 2 → ZP) c = (769 ^ 2)⁻¹ := by rw [PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin]; simp
  rw [u, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  refine (block_le (by norm_num) c).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← add_sum_erase _ _ (mem_univ 0)]
  refine add_le_add (prod_le_one₀ (fun _ _ => (wave_pos (by norm_num) _).le) fun _ _ => Keep.Noise.wave_le (by norm_num) _)
    ((sum_le_card_nsmul _ _ _ fun j hj => waves_small (ne_of_mem_erase hj)).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have : #(univ.erase (0 : ZP × ZP)) ≤ 769 ^ 2 := card_erase_le.trans (by rw [card_univ, Fintype.card_prod, ZMod.card, sq])
  exact_mod_cast this
end Graupel.Proof.Rows
