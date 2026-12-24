import Quantum.Proof.BaseServe
import Moulin.Proof.Gauss.Core.ManyJoinShift
import Moulin.Proof.Gauss.Numbers.NormalGrid
import Moulin.Proof.Lines.Chain.DitherCoset
import Moulin.Proof.Lines.Chain.DitherNum
open Shared.Gauss Shared.Gauss.Numbers
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open MeasureTheory ProbabilityTheory
open Shared.Gauss.Numbers (RealPair gaussAt onCoset dens)
open Moulin.Proof.Renyi (γ γ1)

theorem mix_apply {Y β : Type} [MeasurableSpace Y] [Inhabited β] [Countable β] (ν : Measure Y) [IsProbabilityMeasure ν]
    {K : Y → PMF β} (h : ∀ b, Measurable fun y => K y b) (b : β) : mix ν K b = ∫⁻ y, K y b ∂ν := by
  have e : ∑' b, ∫⁻ y, K y b ∂ν = 1 := by
    rw [← lintegral_tsum fun b => (h b).aemeasurable]; simp [PMF.tsum_coe]
  exact congrArg (fun p : PMF β => p b) (dif_pos e)
theorem lintegral_pick {ι κ : Type} [Fintype ι] [Fintype κ] {e : κ → ι} (he : Injective e) {f : κ → ℝ → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) : ∫⁻ z, ∏ k, f k (z (e k)) ∂γ ι = ∏ k, ∫⁻ t, f k t ∂γ1 := by
  have i : iIndepFun (fun (k : κ) (z : ι → ℝ) => f k (z (e k))) (γ ι) :=
    ((iIndepFun_pi (μ := fun _ : ι => γ1) (X := fun _ t => t) fun _ => aemeasurable_id).precomp he).comp f hf
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ i fun k => (hf k).comp (measurable_pi_apply _)]
  exact Finset.prod_congr rfl fun k _ => (measurePreserving_eval (fun _ : ι => γ1) (e k)).lintegral_comp (hf k)
variable {cls : Class} {A : Mat} {μ : RealPair} {w : Vec 6 Fq} {y : Pair} (hF : Fits)
def noisy (r : Row) (μ : RealPair) (z : Fin 2816 → ℝ) : RealPair :=
  μ + ((gain r.lift1 • fun k : Fin 1280 => z ⟨k, by omega⟩, gain r.lift2 • fun k : Fin 1536 => z ⟨1280 + k, by omega⟩) : RealPair)
theorem measurable_normal (s₁ s₂ r μ y) : Measurable fun z => normal s₁ s₂ (noisy r μ z) y :=
  (Finset.measurable_prod _ fun _ _ => ((measurable_dens _).comp (measurable_const.sub
    (measurable_const.add ((measurable_pi_apply _).const_mul _)))).ennreal_ofReal).mul
  (Finset.measurable_prod _ fun _ _ => ((measurable_dens _).comp (measurable_const.sub
    (measurable_const.add ((measurable_pi_apply _).const_mul _)))).ennreal_ofReal)
theorem measurable_if (p : Prop) [Decidable p] (s₁ s₂ r μ y) :
    Measurable fun z => if p then normal s₁ s₂ (noisy r μ z) y else 0 := by
  split_ifs
  exacts [measurable_normal .., measurable_const]
theorem measurable_total (s₁ s₂ A r μ w) : Measurable fun z => total s₁ s₂ A (noisy r μ z) w :=
  Measurable.tsum (ι := Pair) fun y => @measurable_if _ (image A y = w) (Classical.propDecidable _) s₁ s₂ r μ y
include hF in
theorem blur_apply : blur cls.row A μ w y = ∫⁻ z, onCoset A
    (gaussAt (rest cls.row.d1 cls.row.lift1) (rest cls.row.d2 cls.row.lift2) (noisy cls.row μ z)) w y ∂γ (Fin 2816) := by
  have : IsProbabilityMeasure (γ (Fin 2816)) := by unfold γ; infer_instance
  refine mix_apply _ (K := fun z => onCoset A (gaussAt _ _ (noisy cls.row μ z)) w) (fun b => ?_) y
  simp only [onCoset_apply (fits hF cls).1.rest_pos (fits hF cls).2.rest_pos]
  exact (@measurable_if _ _ (_) _ _ _ _ _).mul (measurable_total _ _ _ _ _ _).inv
def spot : Fin (5 * 256) ⊕ Fin (6 * 256) → Fin 2816
  | .inl k => ⟨k, by omega⟩
  | .inr k => ⟨1280 + k, by omega⟩
theorem spot_injective : Injective spot := by
  rintro (k | k) (k' | k') h <;> have := congrArg Fin.val h <;> simp only [spot] at this
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))
include hF in
theorem normal_mix : ∫⁻ z, normal (rest cls.row.d1 cls.row.lift1) (rest cls.row.d2 cls.row.lift2) (noisy cls.row μ z) y
    ∂γ (Fin 2816) = normal (width cls.row.d1) (width cls.row.d2) μ y := by
  obtain ⟨a, b⟩ := fits hF cls
  let f : Fin (5 * 256) ⊕ Fin (6 * 256) → ℝ → ℝ≥0∞ := Sum.elim
    (fun k t => .ofReal (dens (rest cls.row.d1 cls.row.lift1) (y.1 k - μ.1 k - gain cls.row.lift1 * t)))
    fun k t => .ofReal (dens (rest cls.row.d2 cls.row.lift2) (y.2 k - μ.2 k - gain cls.row.lift2 * t))
  have hf : ∀ k, Measurable (f k) := by
    rintro (k | k) <;>
      exact ((measurable_dens _).comp (measurable_const.sub (measurable_const_mul _))).ennreal_ofReal
  refine (lintegral_congr fun z => ?_).trans ((lintegral_pick spot_injective hf).trans ?_)
  · rw [Fintype.prod_sum_type, normal]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => congrArg (fun t => ENNReal.ofReal (dens _ t)) (sub_add_eq_sub_sub ..))
      (Finset.prod_congr rfl fun k _ => congrArg (fun t => ENNReal.ofReal (dens _ t)) (sub_add_eq_sub_sub ..))
  · rw [Fintype.prod_sum_type, normal]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => dens_conv a.gain_pos a.rest_pos a.width_pos a.split _)
      (Finset.prod_congr rfl fun k _ => dens_conv b.gain_pos b.rest_pos b.width_pos b.split _)
include hF in
theorem blur_off (h : image A y ≠ w) : blur cls.row A μ w y = 0 := by
  simp only [blur_apply hF, onCoset_apply (fits hF cls).1.rest_pos (fits hF cls).2.rest_pos, if_neg h, zero_mul, lintegral_zero]
theorem onCoset_shift {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (A : Mat) (m : RealPair) (w : Vec 6 Fq) (v y : Pair) :
    onCoset A (gaussAt s₁ s₂ (m + Core.Join.cast v)) (w + image A v) (y + v) = onCoset A (gaussAt s₁ s₂ m) w y := by
  have e : (onCoset A (gaussAt s₁ s₂ m) w).map (Equiv.addRight v) =
      onCoset A (gaussAt s₁ s₂ (m + Core.Join.cast v)) (w + image A v) :=
    Core.Join.given_equiv (Equiv.addRight v) (fun x => Core.Join.gaussAt_shift h₁ h₂ m v x) fun x => by
      rw [Equiv.coe_addRight, Numbers.image_add, add_left_inj]
  rw [← e]; exact map_inj_apply (Equiv.addRight v).injective _ y
include hF in
theorem blur_shift (v : Pair) : blur cls.row A (μ + ((fun k => (v.1 k : ℤ), fun k => (v.2 k : ℤ)) : RealPair)) (w + image A v) =
    (blur cls.row A μ w).map (· + v) := by
  ext y
  obtain ⟨y, rfl⟩ := (Equiv.addRight v).surjective y
  refine Eq.trans ?_ (map_inj_apply (Equiv.addRight v).injective _ y).symm
  rw [blur_apply hF, blur_apply hF]
  refine lintegral_congr fun z => ?_
  rw [noisy, add_right_comm]
  exact onCoset_shift (fits hF cls).1.rest_pos.ne' (fits hF cls).2.rest_pos.ne' A (noisy cls.row μ z) w v y
theorem small : (0 : ℝ) < 1 / 2 ^ 240 ∧ (1 : ℝ) / 2 ^ 240 < 1 := by constructor <;> norm_num
theorem one_le_swapped : 1 ≤ swapped := by
  rw [swapped, le_div_iff₀ (by linarith [small.2])]; linarith [small.1]
variable (G : Good cls A)
include G hF
theorem total_rest (μ w) : let S := total (rest cls.row.d1 cls.row.lift1) (rest cls.row.d2 cls.row.lift2) A μ w
    .ofReal (1 - 1 / 2 ^ 240) ≤ count * S ∧ count * S ≤ .ofReal (1 + 1 / 2 ^ 240) ∧ ∀ n, count * S * (n * S⁻¹) = count * n := by
  intro S
  obtain ⟨a, b⟩ := fits hF cls
  obtain ⟨l, u⟩ := total_near G.1 a.floor_pos b.floor_pos a.le_rest b.le_rest μ w
  have h0 : S ≠ 0 := fun e => by
    rw [show total .. = 0 from e, mul_zero] at l
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 small.2)).not_ge l
  have h1 : S ≠ ⊤ := fun e => by
    rw [show total .. = ⊤ from e, ENNReal.mul_top count_ne_zero] at u
    exact ENNReal.ofReal_ne_top (top_le_iff.1 u)
  exact ⟨l, u, fun n => by rw [mul_comm n, mul_assoc, ← mul_assoc S, ENNReal.mul_inv_cancel h0 h1, one_mul]⟩
theorem le_blur : count * normal (width cls.row.d1) (width cls.row.d2) μ y ≤
    .ofReal (1 + 1 / 2 ^ 240) * blur cls.row A μ (image A y) y := by
  rw [← normal_mix hF, blur_apply hF, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨-, u, e⟩ := total_rest hF G (noisy cls.row μ z) (image A y)
  rw [onCoset_apply (fits hF cls).1.rest_pos (fits hF cls).2.rest_pos, if_pos rfl, ← e]
  exact mul_le_mul_left u _
theorem blur_le : .ofReal (1 - 1 / 2 ^ 240) * blur cls.row A μ w y ≤
    count * normal (width cls.row.d1) (width cls.row.d2) μ y := by
  rw [← normal_mix hF, blur_apply hF, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨l, -, e⟩ := total_rest hF G (noisy cls.row μ z) w
  rw [onCoset_apply (fits hF cls).1.rest_pos (fits hF cls).2.rest_pos, ← e]
  refine mul_le_mul' l (mul_le_mul_left ?_ _)
  split_ifs
  exacts [le_rfl, zero_le]
theorem blur_le_gaussAt : count⁻¹ * blur cls.row A μ w y ≤
    .ofReal swapped * gaussAt (width cls.row.d1) (width cls.row.d2) μ y := by
  obtain ⟨a, b⟩ := fits hF cls
  have p := sub_pos.2 small.2
  have h := (blur_le hF (μ := μ) (w := w) (y := y) G).trans
    (mul_le_mul_right (normal_le_gaussAt G.1 a.floor_pos b.floor_pos a.le_width b.le_width μ y) _)
  rw [swapped, ENNReal.ofReal_div_of_pos p, ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.inv_mul_le_iff count_ne_zero count_ne_top, mul_left_comm,
    ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top]
  exact h
theorem swap_le (b : Vec 6 Fq) (F : Vec 6 Fq → Pair → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => mean (blur cls.row A μ (w + b)) (F w)) ≤
    .ofReal swapped * mean (gaussAt (width cls.row.d1) (width cls.row.d2) μ) fun Z => F (image A Z - b) Z := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun Z => ?_
  rw [tsum_eq_single (image A Z - b) fun w hw => by rw [blur_off hF fun e => hw (eq_sub_of_add_eq e.symm), zero_mul, mul_zero],
    unif_w, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left (blur_le_gaussAt hF G) _
end Moulin.Proof.Lines.Chain.Dither
