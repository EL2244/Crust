import AllLive.Proof.Facts.SampleBase
import AllLive.Proof.Facts.Pad
import Common.Tools.Ratio
/-! # The moments of a nonce and of the pads of one Flag -/
noncomputable section
namespace AllLive.Proof
open Common Common.Hop Real Rime.Lemmas.Sampler Function
open Finset hiding image pi
open Subgaussian (pi pi_apply pi_map pi_eq_each tsum_pi)
open scoped ENNReal

theorem moment_one_eq {α : Type} (a : ℝ) (P Q : PMF α) : moment a P Q 1 = Rime.Constants.moment a P Q := by
  unfold moment Rime.Constants.moment; simp only [Pi.one_apply, mul_one]

theorem nonce_moment (r : Row) (ok : r.Ok) : moment 16384 (sampLaw (32 * r.V, 1) (r.V, 1)) (nonceLaw r) 1 ≤
    .ofReal (exp (16384 * (2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)))) := by
  have hV := ok.width; unfold V₀ at hV
  have h := Rime.Constants.samp_moment (v₁ := (32 * r.V, 1)) (v₂ := (r.V, 1)) ok.sampler
    ⟨one_pos, by dsimp only; omega, by dsimp only; omega⟩ ⟨one_pos, by dsimp only; omega, by dsimp only; omega⟩
  simp only [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [moment_one_eq]
  refine le_trans (le_of_eq rfl) (h.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  unfold Rime.Constants.vector
  have : (0 : ℝ) ≤ 2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) := by positivity
  linarith

/-! ## Pads -/
def padMass (y : ℤ) : ℝ≥0∞ := .ofReal (PV (blk (2 ^ 31) 1) y)
def spareMass (y : ℤ) : ℝ≥0∞ := .ofReal (PV (blk 1 1) y)
def kept : ℝ≥0∞ := .ofReal (1 / (1 - Rime.Constants.void))
def padGauss : PMF ℤ := gauss √(2 ^ 31)
theorem pad_fits : strBits (blk (2 ^ 31) 1) (blk 1 1) ≤ 5440 :=
  (by decide +kernel : 2289 + 20 * (ladder (2 ^ 31) 1).sum + 24 * (ladder 1 1).sum ≤ 5440)
theorem draw_le (x : Pair) : sampLaw (2 ^ 31, 1) (1, 1) x ≤ kept * ((∏ i, padMass (x.1 i)) * ∏ i, spareMass (x.2 i)) := by
  have h := (Rime.Constants.sampLaw_le (v₁ := (2 ^ 31, 1)) (v₂ := (1, 1)) pad_fits x).trans
    (mul_le_mul' le_rfl (Rime.Constants.samp_some (v₁ := (2 ^ 31, 1)) (v₂ := (1, 1)) pad_fits x))
  rw [ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _] at h
  exact h
theorem value_moment : ∑' y, padMass y ^ (16384 : ℝ) * padGauss y ^ (1 - 16384 : ℝ) ≤ .ofReal (exp (16383 * 2 ^ (-92.43 : ℝ))) := by
  have h := Rime.Constants.one_value (v := (2 ^ 31, 1)) ⟨one_pos, by norm_num, by norm_num⟩
  simp only [Nat.cast_one, div_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

variable (r : Row)
/-- The place of value `e` of attempt `k` among the draws. -/
def padSel (t : Fin r.K × Fin 3) : Fin r.padDraws × Fin (5 * 256) :=
  (⟨(3 * t.1 + t.2) / 1280, by have := t.1.2; have := t.2.2; unfold Row.padDraws; omega⟩, ⟨(3 * t.1 + t.2) % 1280, by omega⟩)
theorem padSel_injective : Injective (padSel r) := fun a b h => by
  have h1 := congrArg (fun p => p.1.val) h; have h2 := congrArg (fun p => p.2.val) h
  have := a.2.2; have := b.2.2
  simp only [padSel] at h1 h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
/-- The three values of each attempt, from Sample. -/
def valuesLaw : PMF (Fin r.K → Fin 3 → ℤ) := (each r.padDraws fun _ => sampLaw (2 ^ 31, 1) (1, 1)).map r.padValues
theorem values_le (u : Fin r.K → Fin 3 → ℤ) : valuesLaw r u ≤ kept ^ r.padDraws * ∏ k, ∏ e, padMass (u k e) := by
  have h := marginal_le _ kept padMass spareMass (pv_tsum _) (pv_tsum _) draw_le (padSel r) (padSel_injective r) (uncurry u)
  rw [Fintype.prod_prod_type] at h
  refine le_trans (le_of_eq ?_) h
  have e : valuesLaw r = ((each r.padDraws fun _ => sampLaw (2 ^ 31, 1) (1, 1)).map
      fun G t => (G (padSel r t).1).1 (padSel r t).2).map (Equiv.curry _ _ _) := by
    rw [PMF.map_comp]; rfl
  rw [e, Subgaussian.map_equiv_apply]; rfl
theorem values_moment : moment 16384 (valuesLaw r) (pi fun _ => pi fun _ => padGauss) 1 ≤
    .ofReal (exp (16383 * 2 ^ (-118.1 : ℝ))) ^ r.padDraws * .ofReal (exp (16383 * 2 ^ (-92.43 : ℝ))) ^ (3 * r.K) := by
  have c0 : 0 ≤ 1 / (1 - Rime.Constants.void) := by unfold Rime.Constants.void; norm_num
  have a0 : (0 : ℝ) ≤ 16384 := by norm_num
  let f (y : ℤ) := padMass y ^ (16384 : ℝ) * padGauss y ^ (1 - 16384 : ℝ)
  have e : ∀ u : Fin r.K → Fin 3 → ℤ, valuesLaw r u ^ (16384 : ℝ) * (pi fun _ => pi fun _ => padGauss) u ^ (1 - 16384 : ℝ) * 1 ≤
      (kept ^ (16384 : ℝ)) ^ r.padDraws * ∏ k, ∏ e, f (u k e) := fun u => by
    rw [mul_one]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (values_le r u) a0) le_rfl).trans (le_of_eq ?_)
    simp only [pi_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ a0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (r.padDraws : ℝ),
      ENNReal.rpow_mul, ENNReal.rpow_natCast, mul_assoc, ← ENNReal.prod_rpow_of_nonneg a0,
      ← ENNReal.prod_rpow_of_ne_top fun _ _ => ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun k _ => ?_)
    rw [← ENNReal.prod_rpow_of_nonneg a0, ← ENNReal.prod_rpow_of_ne_top fun _ _ => PMF.apply_ne_top _ _, ← prod_mul_distrib]
  refine (ENNReal.tsum_le_tsum e).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_pi (B := fun _ => Fin 3 → ℤ) fun _ w => ∏ e, f (w e), tsum_prod_fun fun _ => f]
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  refine mul_le_mul' (pow_le_pow_left' ?_ _) (pow_le_pow_left' value_moment _)
  rw [kept, ENNReal.ofReal_rpow_of_nonneg c0 a0]
  exact ENNReal.ofReal_le_ofReal Rime.Constants.void_pow

/-- The pad from three values. -/
def joined (g : Fin 3 → ℤ) : ℤ := g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2
theorem joined_near : RatioLe (.ofReal (1 + 1 / 2 ^ 91)) ((pi fun _ : Fin 3 => padGauss).map joined) rounded := fun x => by
  refine le_trans (le_of_eq ?_) ((padNear x).trans (le_of_eq ?_))
  · rw [pi_eq_each]; rfl
  · have m : Measurable fun ξ : ℝ => round (ς * ξ) := by
      simp only [round_eq]; exact (by fun_prop : Measurable fun ξ : ℝ => ς * ξ + 1 / 2).floor
    rw [rounded, MeasureTheory.Measure.toPMF_apply, MeasureTheory.Measure.map_apply m (MeasurableSet.singleton x)]
    rfl
theorem pads_moment (ok : r.Ok) :
    moment 16384 ((each r.padDraws fun _ => sampLaw (2 ^ 31, 1) (1, 1)).map (padOf r)) (each r.K fun _ => rounded) 1 ≤
      .ofReal (exp (16384 * (r.K * (3 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 91)))) := by
  have a1 : (1 : ℝ) < 16384 := by norm_num
  have e1 : (each r.padDraws fun _ => sampLaw (2 ^ 31, 1) (1, 1)).map (padOf r) = (valuesLaw r).map fun u k => joined (u k) := by
    rw [valuesLaw, PMF.map_comp]; rfl
  have e2 : (pi fun _ : Fin r.K => pi fun _ : Fin 3 => padGauss).map (fun u k => joined (u k)) =
      each r.K fun _ => (pi fun _ : Fin 3 => padGauss).map joined := by
    rw [← pi_eq_each, pi_map]
  have k1 : (1 : ℝ≥0∞) ≤ .ofReal (1 + 1 / 2 ^ 91) := ENNReal.one_le_ofReal.2 (by norm_num)
  refine (moment_ratio a1 _ _ _ (k := .ofReal (1 + 1 / 2 ^ 91) ^ r.K) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (one_le_pow₀ k1) (ratioLe_each_pow r.K fun _ => joined_near) 1).trans ?_
  rw [e1, ← e2]
  have hm := Moment.moment_map a1 (valuesLaw r) (pi fun _ : Fin r.K => pi fun _ : Fin 3 => padGauss)
    (fun u (k : Fin r.K) => joined (u k)) 1
  refine (mul_le_mul' le_rfl (hm.trans (values_moment r))).trans ?_
  have hk : ENNReal.ofReal (1 + 1 / 2 ^ 91) ≤ .ofReal (exp (1 / 2 ^ 91)) :=
    ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (1 / 2 ^ 91 : ℝ)])
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (pow_le_pow_left' hk _) (by norm_num)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_pow (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_mul, ← exp_add, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have hd : (r.padDraws : ℝ) ≤ r.K := by
    have := ok.attempts; exact_mod_cast (by unfold Row.padDraws; omega : r.padDraws ≤ r.K)
  have hK : (0 : ℝ) ≤ r.K := Nat.cast_nonneg _
  have hx : (0 : ℝ) ≤ 2 ^ (-92.43 : ℝ) := by positivity
  have hy : (0 : ℝ) ≤ 2 ^ (-118.1 : ℝ) := by positivity
  generalize (2 : ℝ) ^ (-92.43 : ℝ) = x at *
  generalize (2 : ℝ) ^ (-118.1 : ℝ) = y at *
  have hz : (0 : ℝ) ≤ 1 / 2 ^ 91 := by positivity
  generalize (1 / 2 ^ 91 : ℝ) = z at *
  push_cast
  nlinarith [mul_nonneg hK hx, mul_nonneg hK hy, mul_nonneg hK hz, mul_le_mul_of_nonneg_right hd hy]

theorem samples : Samples := fun r ok => ⟨nonce_moment r ok, by
  have a1 : (1 : ℝ) < 16384 := by norm_num
  refine (Moment.moment_bind a1 _ _ _ _ 1).trans (le_trans (le_of_eq ?_) (pads_moment r ok))
  simp only [Moment.moment_self a1]
  refine congrArg _ (funext fun b => ?_)
  simp only [avg, Pi.one_apply, mul_one, PMF.tsum_coe]⟩
end AllLive.Proof
