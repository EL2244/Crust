import Rime.Proof.Figures.Put
import Rime.Proof.Figures.Rows
import Rime.Proof.Lemmas.Hybrids.TNSound2
import Rime.Proof.Lemmas.Renyi.NumLoss
open Rime.Lemmas
noncomputable section
namespace Rime.Num
open Real Rime.Constants MeasureTheory ProbabilityTheory Set
open Rime.Lemmas.Hybrids.TN (expLowZ expLowZ_le)
open Rime.Lemmas.RenyiNumbers (rup le_rup expNeg exp_neg_le millsLo millsLo_le)

theorem integral_exp (μ B : ℝ) : ∫ z, exp (μ - B * z) ∂gaussianReal 0 1 = exp (μ + B ^ 2 / 2) := by
  have m : ∫ z, exp (-B * z) ∂gaussianReal 0 1 = exp (B ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-B)
    simpa [mgf] using this
  simp only [sub_eq_add_neg, exp_add, ← neg_mul]
  rw [integral_const_mul, m]
theorem le_tilt {t : ℝ} (ht : 0 < t) (x : ℝ) : x ≤ 3 / (8 * t) * exp (t * x) := by
  have a := add_one_le_exp (t * x - 1)
  have b : exp (-1 : ℝ) ≤ 3 / 8 := by have := exp_neg_one_lt_d9; linarith
  rw [sub_eq_add_neg, exp_add] at a
  have c := mul_le_mul_of_nonneg_left b (exp_pos (t * x)).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
theorem put_tilt {φ : ℝ} (hφ : 0 < φ) (μ B : ℝ) {t : ℕ} (ht : 0 < t) :
    put φ μ B ≤ 3 / (8 * t) * φ ^ (t + 1) * exp (-t * μ + (t * B) ^ 2 / 2) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine (integral_mono (integrable_put hφ.le μ B) ((integrable_exp (-t * μ) (-t * B)).const_mul (3 / (8 * t) * φ ^ (t + 1)))
    fun z => max_le ?_ (by positivity)).trans (le_of_eq ?_)
  · have a := add_one_le_exp (μ - B * z - log φ)
    have e : exp (μ - B * z) = φ * exp (μ - B * z - log φ) := by rw [exp_sub _ (log φ), exp_log hφ]; field_simp
    have b := mul_le_mul_of_nonneg_left (le_tilt ht' (log φ - (μ - B * z))) hφ.le
    have e' : exp (t * (log φ - (μ - B * z))) = φ ^ t * exp (-t * μ - -t * B * z) := by
      rw [← exp_log (pow_pos hφ t), log_pow, ← exp_add]; congr 1; ring
    rw [e'] at b; rw [e]
    calc _ ≤ φ * (log φ - (μ - B * z)) := by nlinarith
      _ ≤ _ := b.trans (le_of_eq (by ring))
  · rw [integral_const_mul, integral_exp]; congr 2; ring
theorem call_tilt {φ : ℝ} (hφ : 0 < φ) (μ B : ℝ) {t : ℕ} (ht : 0 < t) :
    call φ μ B ≤ 3 / (8 * t) * φ ^ (t + 1) * exp ((t + 1) * μ + ((t + 1) * B) ^ 2 / 2) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine (integral_mono (integrable_call φ μ B) ((integrable_exp ((t + 1) * μ) ((t + 1) * B)).const_mul (3 / (8 * t) * φ ^ (t + 1)))
    fun z => max_le ?_ (by positivity)).trans (le_of_eq ?_)
  · set x := log φ + (μ - B * z) with hx
    have e : φ * exp (μ - B * z) = exp x := by rw [hx, exp_add, exp_log hφ]
    have a : exp x - 1 ≤ x * exp x := by
      have := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
      rw [← exp_add] at this; simp at this; linarith
    have b := mul_le_mul_of_nonneg_right (le_tilt ht' x) (exp_pos x).le
    have e' : exp (t * x) * exp x = φ ^ (t + 1) * exp ((t + 1) * μ - (t + 1) * B * z) := by
      rw [← exp_log (pow_pos hφ (t + 1)), log_pow, ← exp_add, ← exp_add, hx]; congr 1; push_cast; ring
    rw [e]; rw [mul_assoc, e'] at b
    exact a.trans (b.trans (le_of_eq (by ring)))
  · rw [integral_const_mul, integral_exp]
theorem Qf_three : 1 / 2000 ≤ LiftOpen.Qf 3 := by
  refine le_trans ?_ (millsLo_le (k := 3) (by norm_num))
  have a : 1 / 149 ≤ exp (-(3 : ℝ) ^ 2 / 2) := by
    have : exp (5 : ℝ) ≤ 149 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5).trans (by norm_num)
    refine le_trans ?_ (exp_le_exp.2 (show (-5 : ℝ) ≤ _ by norm_num))
    rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) this
  have b : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d2]⟩
  have c : 1 / 149 / 2.51 ≤ RenyiNumbers.phi 3 := div_le_div₀ (exp_pos _).le a (by positivity) b
  unfold millsLo; norm_num at c ⊢; linarith
theorem le_put {φ μ B c : ℝ} (hφ : 0 ≤ φ) (hB : 0 ≤ B) (hc : 0 ≤ c) (h : c ≤ φ - exp (μ - 3 * B)) : c / 2000 ≤ put φ μ B := by
  have i : ∫ z, (Ioi (3 : ℝ)).indicator (fun _ => c) z ∂gaussianReal 0 1 ≤ put φ μ B :=
    integral_mono ((integrable_const c).indicator measurableSet_Ioi) (integrable_put hφ μ B) fun z => by
      by_cases hz : z ∈ Ioi (3 : ℝ)
      · rw [indicator_of_mem hz]
        have : exp (μ - B * z) ≤ exp (μ - 3 * B) := exp_le_exp.2 (by nlinarith [mem_Ioi.1 hz])
        exact le_max_of_le_left (by linarith)
      · rw [indicator_of_notMem hz]; exact le_max_right ..
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at i
  have := mul_le_mul_of_nonneg_right Qf_three hc
  unfold LiftOpen.Qf at this; linarith

def putOk (P : Place) (t n : ℕ) : Bool :=
  let φ : ℚ := P.Phi / 2 ^ 64; let b : ℚ := 2 * P.Qb / P.Z; let y := rup (t * (t + 1) * (b * (1 + 1 / 2 ^ 54)) / 2 + t / 2 ^ 63)
  decide (0 < t ∧ 3 / (8 * t) * (φ + 1 / 2 ^ 88) ^ (t + 1) ≤ expLowZ (-y) / 2 ^ 52 ∧ ((n : ℚ) / 2 ^ 16) ^ 2 ≤ b ∧
    1 / 100 ≤ φ - expNeg (P.lnMZ / P.Z + 3 * (n / 2 ^ 16)))
variable {ℓ : Line} {P : Place} {t n : ℕ} (h : (ofPlace ℓ P).Fine 1) (hf : Floored P) (k : putOk P t n = true)
include h hf
theorem qe_le : 1 / 10 ≤ 1 - 1 / (ofPlace ℓ P).M - delta0 P := by
  have hφ := phi_pos hf; have hM := phi_M h hf; have hB := bf_le h hf; have hM1 := M_ge h hf
  have t88 : (0 : ℝ) < 2 ^ (-88 : ℤ) := by positivity
  have hlog : log (phi P) ≤ -bf P ^ 2 / 2 - P.lnMZ / P.Z + bf P ^ 2 := by
    have h1 : phi P ≤ exp (-((P.lnMZ : ℝ) / P.Z)) := by
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]; change _ * (ofPlace ℓ P).M ≤ 1; nlinarith
    have := (log_le_iff_le_exp hφ).2 h1; nlinarith [sq_nonneg (bf P)]
  have a2 := put_le hφ.le hB.1.le hlog
  have h1 : 1 / (ofPlace ℓ P).M ≤ 0.78 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : phi P ≤ 0.8 := by nlinarith
  have : delta0 P ≤ 0.8 * (1 / 64 + 1 / 8) := a2.trans (by nlinarith [mul_pos hφ hB.1])
  linarith
include k
theorem delta0_ge : 1 / 2 ^ 20 ≤ delta0 P := by
  simp only [putOk, decide_eq_true_eq] at k
  obtain ⟨-, -, k1, k2⟩ := k
  have hZ : (0 : ℝ) < P.Z := h.Z_pos
  have b : (n : ℝ) / 2 ^ 16 ≤ bf P := le_sqrt_of_sq_le (by have := (Rat.cast_le (K := ℝ)).2 k1; push_cast at this; exact this)
  have e := exp_neg_le (y := P.lnMZ / P.Z + 3 * (n / 2 ^ 16)) (by positivity)
  have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at e k2'
  have : exp (-bf P ^ 2 / 2 - P.lnMZ / P.Z - 3 * bf P) ≤ exp (-((P.lnMZ : ℝ) / P.Z + 3 * (n / 2 ^ 16))) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg (bf P)])
  refine le_trans (by norm_num) (le_put (c := 1 / 100) (phi_pos hf).le (bf_le h hf).1.le (by norm_num) ?_)
  unfold phi; linarith
theorem dOpen_small : dOpen P ≤ 1 / 2 ^ 51 := by
  simp only [putOk, decide_eq_true_eq] at k
  obtain ⟨k0, k1, -, -⟩ := k
  have hφ := phi_pos hf; have hB := bf_le h hf
  have hZ : (2 : ℝ) ^ 32 ≤ P.Z := by exact_mod_cast hf.2.2.1
  have z1 (m : ℕ) : (2 : ℝ) ^ (-(m : ℤ)) = 1 / 2 ^ m := by rw [zpow_neg, zpow_natCast, one_div]
  have z54 := z1 54; have z88 := z1 88; have z100 := z1 100; have z62 := z1 62
  push_cast at z54 z88 z100 z62
  set B := bf P * √(1 + 2 ^ (-54 : ℤ)) with hBd
  set z := (1 + bf P) / (2 ^ 32 * P.Z) with hz
  have hz0 : 0 ≤ z := by rw [hz]; have := hB.1; positivity
  have hz1 : z ≤ 1 / 2 ^ 63 := by rw [hz, div_le_iff₀ (by positivity)]; nlinarith
  have sq : B ^ 2 = 2 * P.Qb / P.Z * (1 + 1 / 2 ^ 54) := by
    rw [hBd, mul_pow, sq_sqrt (by positivity), z54, bf, sq_sqrt (by positivity)]
  have e : dOpen P = (1 + 2 ^ (-100 : ℤ)) * max (put (phi P) (-z - B ^ 2 / 2) B) (call (phi P + 2 ^ (-88 : ℤ)) (-B ^ 2 / 2) B) +
      z + 2 ^ (-62 : ℤ) := rfl
  set y := rup (t * (t + 1) * (2 * (P.Qb : ℚ) / P.Z * (1 + 1 / 2 ^ 54)) / 2 + t / 2 ^ 63) with hy
  have y1 : (t : ℝ) * (t + 1) * B ^ 2 / 2 + t / 2 ^ 63 ≤ y := by
    have := (Rat.cast_le (K := ℝ)).2 ((le_rup _).trans hy.ge); push_cast at this; rw [sq]; exact this
  have k2 : 3 / (8 * t) * (phi P + 1 / 2 ^ 88) ^ (t + 1) * exp (y : ℝ) ≤ 1 / 2 ^ 52 := by
    have a := (Rat.cast_le (K := ℝ)).2 k1
    have b := expLowZ_le (-y)
    push_cast at a b
    have c := mul_le_mul_of_nonneg_right (a.trans (div_le_div_of_nonneg_right b (by positivity))) (exp_pos (y : ℝ)).le
    rw [div_mul_eq_mul_div (exp _), ← exp_add, neg_add_cancel, exp_zero] at c
    exact c
  have ht : (0 : ℝ) ≤ t := by positivity
  have m : max (put (phi P) (-z - B ^ 2 / 2) B) (call (phi P + 2 ^ (-88 : ℤ)) (-B ^ 2 / 2) B) ≤ 1 / 2 ^ 52 := by
    refine max_le ((put_tilt hφ _ _ k0).trans (le_trans ?_ k2)) ((call_tilt (by positivity) _ _ k0).trans (le_trans ?_ k2))
    · have := mul_le_mul_of_nonneg_left hz1 ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ.le (le_add_of_nonneg_right (by positivity)) _) (by positivity))
        (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (by positivity)
    · rw [z88]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [div_nonneg ht (show (0 : ℝ) ≤ 2 ^ 63 by positivity)])) (by positivity)
  rw [e, z100, z62]
  have := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 100 by positivity)
  refine le_trans (add_le_add (add_le_add this hz1) le_rfl) (by norm_num)
end Rime.Num
