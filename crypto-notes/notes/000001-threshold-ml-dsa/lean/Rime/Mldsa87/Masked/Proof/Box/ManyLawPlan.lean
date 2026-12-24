import Common.Hops.Proof.LawVia
import Common.Hops.Proof.Renyi
import Rime.Mldsa87.Masked.Proof.Box.ManySpec
open Common.Hop Common.Hop.Moment Rime.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table flagLaw)
open Rime.Mldsa87.Constants (wide onCoset centre)
open Rime.Constants (coin after)
open scoped ENNReal
variable {β γ : Type} {a : ℝ}

theorem moment_one (a : ℝ) (p q : PMF β) : Constants.moment a p q = Hop.moment a p q 1 := by
  simp only [Constants.moment, Hop.moment, Pi.one_apply, mul_one]
theorem moment_of_le (ha : 1 < a) {p q : PMF β} {e : ℝ≥0∞} (h : ∀ x, p x ≤ e * q x) : Hop.moment a p q 1 ≤ e ^ a := by
  have a0 : 0 < a := by linarith
  calc _ ≤ ∑' x, e ^ a * q x := ENNReal.tsum_le_tsum fun x => by
        rw [Pi.one_apply, mul_one]
        calc p x ^ a * q x ^ (1 - a) ≤ (e * q x) ^ a * q x ^ (1 - a) := by gcongr; exact h x
          _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, mul_assoc, split_rpow (q.apply_ne_top x) a0]
    _ = _ := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
theorem ex_log {e : ℝ} (he : 0 < e) (a : ℝ) : ENNReal.ofReal e ^ a = ex (a * Real.log e) := by
  rw [mul_comm, ← ex_rpow, ex, Real.exp_log he]
theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem ex_pow (x : ℝ) (n : ℕ) : ex x ^ n = ex (n * x) := by
  rw [← ENNReal.rpow_natCast, ex_rpow, mul_comm]
theorem moment_same (ha : 1 < a) (p : PMF β) : Hop.moment a p p 1 = 1 := by
  rw [moment_self ha]; exact avg_const p 1
theorem moment_point (p q : PMF β) (x : β) (D : ℝ≥0∞) {w : β → ℝ≥0∞} (h : ∀ b, w b ≤ 1 + if b = x then D else 0) :
    Hop.moment a p q w ≤ Hop.moment a p q 1 + p x ^ a * q x ^ (1 - a) * D := by
  refine (moment_mono a p q h).trans (le_of_eq ?_)
  simp only [Hop.moment, mul_add, ENNReal.tsum_add, Pi.one_apply]
  congr 1
  rw [tsum_eq_single x fun b hb => by simp [hb]]; simp
variable {ρ : Row} {A : Mat} {c : Challenge} {h : ℕ} {N : Fin h → Pair} {w : Fin h → Vec 8 Fq}
theorem plan_le (ha : 1 < a) (l l' : Law) {D : ℝ≥0∞}
    (hs : Hop.moment a (sumLaw (ρ := ρ) l A c N w) (sumLaw (ρ := ρ) l' A c N w) 1 ≤ 1 + D) :
    Hop.moment a (planLaw (ρ := ρ) l A c N w) (planLaw (ρ := ρ) l' A c N w) 1 ≤
      ∏ i, Hop.moment a (flag (ρ := ρ) l A c (N i) (w i)) (flag (ρ := ρ) l' A c (N i) (w i)) 1 +
      (∏ i, flag (ρ := ρ) l A c (N i) (w i) true ^ a * flag (ρ := ρ) l' A c (N i) (w i) true ^ (1 - a)) * D := by
  refine (moment_bind ha _ _ _ _ _).trans ((moment_point _ _ (fun _ => true) D fun f => ?_).trans ?_)
  · by_cases hf : ∀ i, f i
    · have : f = fun _ => true := funext fun i => hf i
      rw [if_pos hf, if_pos hf, if_pos this]
      exact (moment_map ha _ _ _ 1).trans hs
    · rw [if_neg hf, if_neg hf, moment_same ha]; exact le_self_add
  · rw [each_apply, each_apply, prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (by linarith),
      ENNReal.prod_rpow_of_ne_top fun i _ => PMF.apply_ne_top _ _]
    exact add_le_add (moment_each ha h _ _) le_rfl
theorem coin_true {r : ℝ} (h : r ≤ 1) : coin r true = .ofReal r :=
  min_eq_left (ENNReal.ofReal_le_one.2 h)
theorem set_le (ha : 1 < a) {M y : ℝ} (hM : 1 < M) (hy : 0 ≤ y) {x : ℝ≥0∞} (hx : x ≤ .ofReal ((1 + y) / M)) :
    x ^ a * coin (1 / M) true ^ (1 - a) ≤ .ofReal ((1 + y) ^ a / M) := by
  have M0 : 0 < M := by linarith
  rw [coin_true (by rw [div_le_one M0]; exact hM.le)]
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.div_rpow (by positivity) M0.le, one_div, Real.inv_rpow M0.le,
    ← Real.rpow_neg M0.le, div_eq_mul_inv, ← Real.rpow_neg M0.le, mul_assoc, ← Real.rpow_add M0,
    show -a + -(1 - a) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
theorem prod_one_add (x : Fin h → ℝ) {top : ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ top) :
    ∏ i, (1 + x i) ≤ 1 + Real.exp (h * top) * ∑ i, x i := by
  have s0 : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => (hx i).1
  have s1 : ∑ i, x i ≤ h * top := (sum_le_card_nsmul _ _ _ fun i _ => (hx i).2).trans (by simp)
  have p : ∏ i, (1 + x i) ≤ Real.exp (∑ i, x i) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [(hx i).1]) fun i _ => by linarith [Real.add_one_le_exp (x i)]
  have q := Real.add_one_le_exp (-∑ i, x i)
  have r : Real.exp (-∑ i, x i) * Real.exp (∑ i, x i) = 1 := by rw [← Real.exp_add]; simp
  have t := Real.exp_le_exp.2 s1
  nlinarith [Real.exp_pos (∑ i, x i), mul_le_mul_of_nonneg_left t s0,
    mul_le_mul_of_nonneg_right q (Real.exp_pos (∑ i, x i)).le]
theorem plan_real (ha : 1 < a) {fF y top : ℝ} (hM : 1 < rowM ρ) (hy : 0 ≤ y) (x : Fin h → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ top)
    (H : ∀ i, let p := Constants.onCoset A (Constants.wide 1 ρ.V 0) (w i)
      Constants.moment a (p.bind (Constants.flagLaw ρ c (N i))) (coin (1 / rowM ρ)) ≤ .ofReal (1 + fF) ∧
      p.bind (Constants.flagLaw ρ c (N i)) true ≤ .ofReal ((1 + y) / rowM ρ) ∧
      Constants.moment a (after p (Constants.flagLaw ρ c (N i)) (· = true)) (Constants.onCoset A (Constants.wide 1 ρ.V (Constants.centre ρ.L c (N i))) (w i)) ≤ .ofReal (1 + x i)) :
    Hop.moment a (planLaw (ρ := ρ) .real A c N w) (planLaw (ρ := ρ) .ideal A c N w) 1 ≤
      ex (h * fF) + .ofReal (((1 + y) ^ a / rowM ρ) ^ h * Real.exp (h * top)) * ∑ i, .ofReal (x i) := by
  have hs : Hop.moment a (sumLaw (ρ := ρ) .real A c N w) (sumLaw (ρ := ρ) .ideal A c N w) 1 ≤
      1 + ex (h * top) * ∑ i, .ofReal (x i) := by
    refine (moment_map ha _ _ _ 1).trans ((moment_each ha h _ _).trans ?_)
    refine (prod_le_prod' fun i _ => (moment_one ..).symm.trans_le (H i).2.2).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [(hx i).1], ← ENNReal.ofReal_sum_of_nonneg fun i _ => (hx i).1,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i _ => (hx i).1))]
    exact ENNReal.ofReal_le_ofReal (prod_one_add x hx)
  refine (plan_le ha _ _ hs).trans (add_le_add ?_ ?_)
  · refine (prod_le_prod' (g := fun _ => ex fF) fun i _ => ((moment_one ..).symm.trans_le (H i).1).trans
      (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp fF]))).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin, ex_pow]
  · rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine mul_le_mul_left ((prod_le_prod' fun i _ => set_le ha hM hy (H i).2.1).trans ?_) _
    rw [prod_const, card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
theorem plan_peel (ha : 1 < a) {e : ℝ≥0∞} (he : 1 ≤ e)
    (H : ∀ x, sumLaw (ρ := ρ) .ideal A c N w x ≤ e * sumLaw (ρ := ρ) .peeled A c N w x) :
    Hop.moment a (planLaw (ρ := ρ) .ideal A c N w) (planLaw (ρ := ρ) .peeled A c N w) 1 ≤ e ^ a := by
  refine (moment_bind ha _ _ _ _ _).trans ((moment_mono _ _ _ (w' := fun _ => e ^ a) fun f => ?_).trans ?_)
  · by_cases hf : ∀ i, f i
    · rw [if_pos hf, if_pos hf]; exact (moment_map ha _ _ _ 1).trans (moment_of_le ha H)
    · rw [if_neg hf, if_neg hf, moment_same ha]; exact ENNReal.one_le_rpow he (by linarith)
  · exact ((moment_self ha _ _).trans (avg_const _ _)).le
end Rime.Mldsa87.MaskedForm.Core.Many
