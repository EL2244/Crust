import RimeCapped.Proof.Basics
import Common.Tools.Renyi
import Rime.Proof.Lemmas.Gaussian.HintSplitAsm
import Rime.Proof.Lemmas.Gaussian.HintSplitFlag
import Rime.Proof.Lemmas.Gaussian.HintSplitR2
import Rime.Proof.Lemmas.Hybrids.GQA1
/-! # A draw with a test, in terms of weights -/
noncomputable section
namespace RimeCapped
open Classical Real Common
open Rime.Lemmas Rime.Lemmas.Renyi Rime.Lemmas.GaussianHints
open scoped ENNReal
variable {α : Type} (p : PMF α) (acc : α → PMF Bool)

theorem mean_run (g : α × Bool → ℝ≥0∞) (h : ∀ y, g (y, false) = 0) :
    mean (p.bind fun y => (y, ·) <$> acc y) g = ∑' y, p y * acc y true * g (y, true) := by
  rw [mean_bind, mean]
  exact tsum_congr fun y => by rw [mean_map', mean_bool, h, mul_zero, add_zero, mul_assoc]
theorem run_flag : (Prod.snd <$> p.bind fun y => (y, ·) <$> acc y) true = ∑' y, p y * acc y true := by
  rw [map_apply', mean_run _ _ _ fun _ => ind_neg (by simp)]
  simp
theorem run_given (h : ∑' y, p y * acc y true ≠ 0) (y : α) :
    (Prod.fst <$> given (p.bind fun y => (y, ·) <$> acc y) (·.2)) y = p y * acc y true / ∑' y, p y * acc y true := by
  have e : (p.bind fun y => (y, ·) <$> acc y).toOuterMeasure {x | x.2} = ∑' y, p y * acc y true := by
    rw [← run_flag, map_apply', mean_ind]
  have k := mul_mean_given (p.bind fun y => (y, ·) <$> acc y) (·.2) fun x => ind (x.1 = y)
  rw [e, mean_run _ _ _ fun _ => by simp] at k
  rw [map_apply', ENNReal.eq_div_iff h (e ▸ event_ne_top _ _), k, tsum_eq_single y fun b hb => by simp [ind_neg hb]]
  simp

/-- The bounds at one point, for the chance r to accept at the exponent θ. -/
theorem point_bounds {a d0 θ r : ℝ} (ha : 2 ≤ a) (hd : 0 ≤ d0) (r0 : 0 ≤ r) (lo : min 1 (exp θ) - d0 ≤ r) (hi : r ≤ min 1 (exp θ))
    (sure : 0 ≤ θ → r = 1) : r * exp (-θ) ≤ 1 ∧ 1 - r * exp (-θ) ≤ max θ 0 + d0 * exp (-θ) ∧
      Resp.Psi a (r * exp (-θ)) ≤ (if 0 < θ then exp (-a * θ) - 1 + a * θ else 0) + a ^ 2 * d0 ^ 2 / 2 * exp (-θ) ^ 2 := by
  have T0 := exp_pos (-θ)
  have e : exp θ * exp (-θ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have u1 : r * exp (-θ) ≤ 1 := (mul_le_mul_of_nonneg_right (hi.trans (min_le_right _ _)) T0.le).trans_eq e
  have k : 0 ≤ a ^ 2 * d0 ^ 2 / 2 * exp (-θ) ^ 2 := by positivity
  refine ⟨u1, ?_⟩
  rcases le_or_gt 0 θ with c | c
  · have t := add_one_le_exp (-θ)
    rw [sure c, one_mul, max_eq_left c, Resp.Psi, ← exp_mul, show -θ * a = -a * θ by ring]
    refine ⟨by nlinarith [mul_nonneg hd T0.le], le_add_of_le_of_nonneg ?_ k⟩
    split_ifs with c'
    · nlinarith
    · simp [le_antisymm (not_lt.1 c') c]
  · rw [min_eq_right (exp_le_one_iff.2 c.le)] at lo
    have l : 1 - r * exp (-θ) ≤ d0 * exp (-θ) := by nlinarith [mul_le_mul_of_nonneg_right lo T0.le]
    rw [max_eq_right c.le, zero_add, if_neg c.not_gt, zero_add]
    refine ⟨l, (Resp.Psi_le_sqD ha (mul_nonneg r0 T0.le) u1).trans ?_⟩
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 u1) l 2) (sq_nonneg a)
    nlinarith

/-- The price of a flag, from the distance of its rate to 1/M. -/
theorem flag_price {P : PMF Bool} {r M y a : ℝ} (hP : P true = .ofReal r) (r0 : 0 ≤ r) (hM : 1 < M) (ha : 2 ≤ a)
    (hy : |M * r - 1| ≤ y) :
    renyi a P (coin (1 / M)) ≤ .ofReal (exp (a ^ 2 * y ^ 2 / (2 * (M - 1)) * exp (a * y * max 1 (1 / (M - 1))))) := by
  have m0 : 0 ≤ 1 / M := by positivity
  have m1 : 1 / M ≤ 1 := (div_le_one (by linarith)).2 hM.le
  have e : coin (1 / M) = Hybrids.coin (.ofReal (1 / M)) := PMF.ext fun
    | true => by rw [coin_true m1, Hybrids.coin_true, min_eq_left (ENNReal.ofReal_le_one.2 m1)]
    | false => by
      rw [coin_false m0 m1, Hybrids.coin_false, min_eq_left (ENNReal.ofReal_le_one.2 m1), ENNReal.ofReal_sub _ m0, ENNReal.ofReal_one]
  have := sub_pos.2 hM
  rw [renyi_eq_sum, e]
  refine (splitFlag hP r0 (ENNReal.ofReal_le_one.1 (hP ▸ P.coe_le_one _)) hM ha hy).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), add_comm]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (add_one_le_exp _))
  rw [mul_assoc a y]
  ring

/-- The price of a release. The ideal weight is f, the real weight is f u, and four means under f are bounded. -/
theorem release_price [Inhabited α] {P P' : PMF α} (f u F1 F2 T : α → ℝ) {a d0 δ A1 A2 A3 A4 : ℝ}
    (hf : ∀ x, 0 ≤ f x) (u0 : ∀ x, 0 ≤ u x) (u1 : ∀ x, u x ≤ 1) (hF1 : ∀ x, 0 ≤ F1 x) (hF2 : ∀ x, 0 ≤ F2 x) (hT : ∀ x, 0 ≤ T x)
    (hd : 0 ≤ d0) (ha : 2 ≤ a) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4)
    (h1 : ∀ x, 1 - u x ≤ F1 x + d0 * T x) (h2 : ∀ x, Resp.Psi a (u x) ≤ F2 x + a ^ 2 * d0 ^ 2 / 2 * T x ^ 2)
    (hs : Summable f) (hZ : 0 < ∑' x, f x)
    (m1 : ∑' x, ENNReal.ofReal (f x * F1 x) ≤ .ofReal (A1 * ∑' x, f x)) (m2 : ∑' x, ENNReal.ofReal (f x * T x) ≤ .ofReal (A2 * ∑' x, f x))
    (m3 : ∑' x, ENNReal.ofReal (f x * F2 x) ≤ .ofReal (A3 * ∑' x, f x))
    (m4 : ∑' x, ENNReal.ofReal (f x * T x ^ 2) ≤ .ofReal (A4 * ∑' x, f x)) (hδ : A1 + d0 * A2 = δ) (δ2 : δ ≤ 1 / 2) :
    (1 - δ) * ∑' x, f x ≤ ∑' x, f x * u x ∧ ∑' x, f x * u x ≤ ∑' x, f x ∧
    ((∀ x, P x = .ofReal (f x * u x / ∑' x, f x * u x)) → (∀ x, P' x = .ofReal (f x / ∑' x, f x)) → renyi a P P' ≤
      .ofReal (exp (min (exp (2 * a * δ) * (A3 + a ^ 2 * d0 ^ 2 / 2 * A4)) (-a * log (1 - δ))))) := by
  have eZ := ENNReal.ofReal_tsum_of_nonneg hf hs
  rw [ENNReal.ofReal_mul (by assumption), eZ] at m1 m2 m3 m4
  have Z0 : ∑' x, ENNReal.ofReal (f x) ≠ 0 := eZ ▸ (ENNReal.ofReal_pos.2 hZ).ne'
  have Zt : ∑' x, ENNReal.ofReal (f x) ≠ ⊤ := eZ ▸ ENNReal.ofReal_ne_top
  obtain ⟨-, su, lo, hi, -⟩ := split_delta f u F1 T hf u0 u1 hF1 hT hd hA1 hA2 h1 Zt m1 m2
  rw [hδ] at lo
  refine ⟨lo, hi, fun hP hP' => ?_⟩
  have δ0 : 0 ≤ δ := hδ ▸ by positivity
  have δ1 : 0 < 1 - δ := by linarith
  have U0 : 0 < ∑' x, f x * u x := (mul_pos δ1 hZ).trans_le lo
  rcases le_total (exp (2 * a * δ) * (A3 + a ^ 2 * d0 ^ 2 / 2 * A4)) (-a * log (1 - δ)) with c | c
  · obtain ⟨R, R0⟩ := split_R f u F1 F2 T (c := 1) hf u0 u1 hF1 hF2 hT one_pos hd ha hA1 hA2 hA3 hA4 h1 h2 Z0 Zt m1 m2 m3 m4
      hδ.le δ2
    simp only [one_mul] at R R0
    have eU := ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hf x) (u0 x)) su
    have e : P = Hybrids.wP fun x => .ofReal (f x * u x) := PMF.ext fun x => by
      rw [split_wP_apply _ R0 (eU ▸ ENNReal.ofReal_ne_top), hP, ENNReal.ofReal_div_of_pos U0, eU, div_eq_mul_inv]
    have e' : P' = Hybrids.wP fun x => .ofReal (f x) := PMF.ext fun x => by
      rw [split_wP_apply _ Z0 Zt, hP', ENNReal.ofReal_div_of_pos hZ, eZ, div_eq_mul_inv]
    rw [min_eq_left c, renyi_eq_sum, e, e']
    refine R.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), add_comm]
    exact ENNReal.ofReal_le_ofReal (add_one_le_exp _)
  · have k : RatioLe (.ofReal (1 - δ)⁻¹) P P' := fun x => by
      rw [hP, hP', ← ENNReal.ofReal_mul (inv_nonneg.2 δ1.le), inv_mul_eq_div, div_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ (hf x) (mul_le_of_le_one_right (hf x) (u1 x)) (mul_pos hZ δ1)
        ((mul_comm _ _).trans_le lo))
    rw [min_eq_right c]
    refine (k.renyi_le (by linarith)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 δ1), rpow_def_of_pos (inv_pos.2 δ1), log_inv]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    nlinarith [log_nonpos δ1.le (sub_le_self 1 δ0)]
end RimeCapped
