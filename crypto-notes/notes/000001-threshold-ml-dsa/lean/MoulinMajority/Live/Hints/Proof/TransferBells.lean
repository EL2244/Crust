import MoulinMajority.Live.Hints.Proof.TransferBase
import Moulin.Proof.Chain.DitherTry
import Common.Smoothing.Proof.Variance
import Common.Tools.Product
/-! # Products of normal densities: their mass and their convolution -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical MeasureTheory ProbabilityTheory
open Shared.Gauss.Numbers (dens nv nv_map dens_conv measurable_dens)
open scoped ENNReal

def bells (a b : ℝ) (μ : Reals) (z : Pair) : ℝ≥0∞ := (∏ i, bell a (z.1 i - μ.1 i)) * ∏ i, bell b (z.2 i - μ.2 i)
theorem bell_eq (s t : ℝ) : bell s t = .ofReal (dens s t) := rfl
theorem bells_eq (a b μ z) : bells a b μ z = Chain.Dither.normal a b μ z := rfl
theorem ideal_eq (κ F) : ideal κ F = ∑' z, bells s₁ s₂ κ z * F z := rfl
theorem measurable_bell (s : ℝ) : Measurable (bell s) := (measurable_dens s).ennreal_ofReal

theorem bell_sum {s : ℝ} (hs : 4 ≤ s) (μ : ℝ) : ∑' n : ℤ, bell s (n - μ) ≤ .ofReal (1 + 1 / 2 ^ 280) := by
  have pos : 0 < s := by linarith
  have u : 0 < s ^ 2 := by positivity
  have r : 0 < √(2 * Real.pi * s ^ 2) := by have := Real.pi_pos; positivity
  have e (n : ℤ) : bell s (n - μ) = .ofReal (Real.exp (-((n : ℝ) - μ) ^ 2 / (2 * s ^ 2)) / √(2 * Real.pi * s ^ 2)) := by
    rw [bell, Smoothing.density, mul_comm (2 * Real.pi), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq pos.le]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((Smoothing.summable_theta u μ).div_const _), tsum_div_const]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀' r).2 ((Smoothing.theta_le u μ).trans ?_))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Smoothing.eps_le_of_ten_le (by nlinarith))) r.le
/-- A bound on the whole mass. -/
def most : ℝ≥0∞ := .ofReal (1 + 1 / 2 ^ 100)
theorem bells_sum {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) (μ : Reals) : ∑' z, bells a b μ z ≤ most := by
  have one {n : ℕ} {s : ℝ} (hs : 4 ≤ s) (v : Fin n → ℝ) : ∑' y : Fin n → ℤ, ∏ i, bell s (y i - v i) ≤ .ofReal (1 + 1 / 2 ^ 280) ^ n := by
    rw [Subgaussian.tsum_pi fun i (y : ℤ) => bell s (y - v i)]
    exact (prod_le_prod' fun i _ => bell_sum hs _).trans_eq (by rw [prod_const, card_fin])
  rw [ENNReal.tsum_prod']
  simp only [bells, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine (mul_le_mul' (one ha _) (one hb _)).trans ?_
  rw [← pow_add, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have x : (0 : ℝ) ≤ 1 / 2 ^ 280 := by positivity
  calc (1 + 1 / 2 ^ 280 : ℝ) ^ (5 * 256 + 6 * 256) ≤ Real.exp (1 / 2 ^ 280) ^ (5 * 256 + 6 * 256) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 2 ^ 280 : ℝ)]) _
    _ = Real.exp ((5 * 256 + 6 * 256 : ℕ) * (1 / 2 ^ 280)) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (1 / 2 ^ 101) := Real.exp_le_exp.2 (by
        rw [show (2 : ℝ) ^ 280 = 2 ^ 101 * 2 ^ 179 by rw [← pow_add], mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
    _ ≤ _ := by
        have := Real.abs_exp_sub_one_le (x := 1 / 2 ^ 101) (by rw [abs_of_nonneg (by positivity)]; norm_num)
        rw [abs_of_nonneg (a := (1 / 2 ^ 101 : ℝ)) (by positivity)] at this
        have := (abs_le.1 this).2
        norm_num at this ⊢; linarith

theorem conv_one {B l r S : ℝ} (hB : 0 < B) (hl : 0 < l) (hr : 0 < r) (hS : 0 < S) (e : S ^ 2 = (l * B) ^ 2 + r ^ 2) (k : ℝ) :
    ∫⁻ t, bell r (k - l * t) ∂gaussianReal 0 (B ^ 2).toNNReal = bell S k := by
  have m : Measurable fun t => bell r (k - l * t) := (measurable_bell r).comp (by fun_prop)
  rw [show (B ^ 2).toNNReal = NNReal.mk (B ^ 2) (sq_nonneg B) from Real.toNNReal_of_nonneg _, ← nv_map B m, bell_eq,
    ← dens_conv (mul_pos hl hB) hr hS e k]
  simp only [nv, bell_eq, mul_assoc]
theorem conv_vec {n : ℕ} {B l r S : ℝ} (hB : 0 < B) (hl : 0 < l) (hr : 0 < r) (hS : 0 < S) (e : S ^ 2 = (l * B) ^ 2 + r ^ 2) (k : Vec n ℝ) :
    ∫⁻ u, ∏ i, bell r (k i - l * u i) ∂normal n B = ∏ i, bell S (k i) := by
  have hf (i) : Measurable fun t => bell r (k i - l * t) := (measurable_bell r).comp (by fun_prop)
  let g := gaussianReal 0 (B ^ 2).toNNReal
  have ind : iIndepFun (fun (i : Fin (n * 256)) (u : Vec n ℝ) => bell r (k i - l * u i)) (Measure.pi fun _ => g) :=
    (iIndepFun_pi (μ := fun _ => g) (X := fun _ t => t) fun _ => aemeasurable_id).comp (fun i t => bell r (k i - l * t)) hf
  rw [normal, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ ind fun i => (hf i).comp (measurable_pi_apply _)]
  exact prod_congr rfl fun i _ => ((measurePreserving_eval (fun _ => g) i).lintegral_comp (hf i)).trans (conv_one hB hl hr hS e _)
/-- The scale from the nonce to the lifted nonce. -/
def lam (lift : ℕ) : ℝ := q * lift / Moulin.P
def stretch (u : Reals) : Reals := (lam row.lift1 • u.1, lam row.lift2 • u.2)
theorem lam_pos {lift : ℕ} (h : 0 < lift) : 0 < lam lift :=
  div_pos (mul_pos (by norm_num [q]) (Nat.cast_pos.2 h)) (by norm_num)
theorem stretch_add (u v : Reals) : stretch (u + v) = stretch u + stretch v := by simp only [stretch, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
theorem measurable_bells (a b : ℝ) (μ : Reals) (z : Pair) : Measurable fun u => bells a b (μ + stretch u) z :=
  (Finset.measurable_prod _ fun i _ => (measurable_bell a).comp (measurable_const.sub (measurable_const.add
    (((measurable_pi_apply i).comp measurable_fst).const_mul _)))).mul
  (Finset.measurable_prod _ fun i _ => (measurable_bell b).comp (measurable_const.sub (measurable_const.add
    (((measurable_pi_apply i).comp measurable_snd).const_mul _))))
theorem conv_bells {B a b S T : ℝ} (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hS : 0 < S) (hT : 0 < T)
    (e₁ : S ^ 2 = (lam row.lift1 * B) ^ 2 + a ^ 2) (e₂ : T ^ 2 = (lam row.lift2 * B) ^ 2 + b ^ 2) (μ : Reals) (z : Pair) :
    ∫⁻ u, bells a b (μ + stretch u) z ∂(normal 5 B).prod (normal 6 B) = bells S T μ z := by
  have (n : ℕ) : IsProbabilityMeasure (normal n B) := by unfold normal; infer_instance
  have m {n : ℕ} (r l : ℝ) (k : Vec n ℝ) : Measurable fun u : Vec n ℝ => ∏ i, bell r (k i - l * u i) :=
    Finset.measurable_prod _ fun i _ => (measurable_bell r).comp (measurable_const.sub ((measurable_pi_apply i).const_mul _))
  rw [bells, ← conv_vec hB (lam_pos (lift := row.lift1) (by decide)) ha hS e₁ fun i => z.1 i - μ.1 i,
    ← conv_vec hB (lam_pos (lift := row.lift2) (by decide)) hb hT e₂ fun i => z.2 i - μ.2 i,
    ← lintegral_prod_mul (m _ _ _).aemeasurable (m _ _ _).aemeasurable]
  refine lintegral_congr fun u => ?_
  simp only [bells, stretch, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_sub]

theorem wide_ge (d : ℕ × ℕ) (lift : ℕ) : Chain.width d ≤ wide d lift := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
theorem four_le : (4 ≤ Chain.rest row.d1 row.lift1 ∧ 4 ≤ Chain.rest row.d2 row.lift2) ∧ (4 ≤ Chain.width row.d1 ∧ 4 ≤ Chain.width row.d2) ∧
    4 ≤ s₁ ∧ 4 ≤ s₂ := by
  obtain ⟨a, b⟩ := Chain.Dither.fits .c32
  have a' : (4 : ℝ) ≤ (Chain.floors .c32).1 := by norm_num [Chain.floors]
  have b' : (4 : ℝ) ≤ (Chain.floors .c32).2 := by norm_num [Chain.floors]
  exact ⟨⟨a'.trans a.le_rest, b'.trans b.le_rest⟩, ⟨a'.trans a.le_width, b'.trans b.le_width⟩,
    (a'.trans a.le_width).trans (wide_ge ..), (b'.trans b.le_width).trans (wide_ge ..)⟩
theorem mass : Mass := fun κ => by
  rw [ideal_eq]
  simp only [mul_one]
  refine (bells_sum four_le.2.2.1 four_le.2.2.2 κ).trans ?_
  rw [most, ← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinMajority.Live.Hints
