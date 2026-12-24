import Graupel.Proof.GRunPlan
import Graupel.Proof.Signer.CBridgeEnv
import Graupel.Proof.Signer.CBridgeUnits
open Common Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Run
open Function MeasureTheory ProbabilityTheory Graupel.Proof.Games Mldsa.LawG
open Graupel (RealPair)
open Graupel.Proof.Signer.Bridge (Meas meas_bind meas_each meas_gauss shown_meas)
open scoped ENNReal

section
variable {O T N : Type} [MeasurableSpace O] [MeasurableSpace T] [Inhabited N] [Countable N] (ν : Measure T)
  [IsProbabilityMeasure ν]
omit [Inhabited N] [Countable N] in
theorem meas_comp {K : T → PMF N} (hK : Meas K) {g : O → T} (hg : Measurable g) : Meas fun y => K (g y) :=
  fun c => (hK c).comp hg
theorem mix_apply {K : T → PMF N} (hK : Meas K) (b : N) : mixture ν K b = ∫⁻ t, K t b ∂ν := Signer.Bridge.mix_apply ν hK b
theorem meas_mix {K : O × T → PMF N} (hK : Meas K) : Meas fun y => mixture ν fun t => K (y, t) := fun b => by
  have e (y : O) : (mixture ν fun t => K (y, t)) b = ∫⁻ t, K (y, t) b ∂ν :=
    mix_apply ν (fun c => (hK c).comp measurable_prodMk_left) b
  simp only [e]
  exact (hK b).lintegral_prod_right'
end

theorem normal_sum {f : ℝ → ℝ≥0∞} (hf : Measurable f) {g c r : ℝ} (h : c ^ 2 + r ^ 2 = g ^ 2) :
    ∫⁻ t, f (g * t) ∂gaussian₁ = ∫⁻ z, ∫⁻ t, f (c * z + r * t) ∂gaussian₁ ∂gaussian₁ := by
  have m (x : ℝ) : Measurable fun t : ℝ => x * t := measurable_const_mul x
  have e : gaussian₁.map (g * ·) = (gaussian₁.map (c * ·)).conv (gaussian₁.map (r * ·)) := by
    simp only [gaussian₁, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero, add_zero, mul_one]
    exact congrArg _ (NNReal.eq h.symm)
  have s : Measurable fun p : ℝ × ℝ => f (p.1 + p.2) := hf.comp measurable_add
  rw [← lintegral_map hf (m g), e, Measure.lintegral_conv hf, lintegral_map s.lintegral_prod_right' (m c)]
  exact lintegral_congr fun z => lintegral_map (hf.comp (measurable_const_add _)) (m r)
def soft (c g dev μ : ℝ) : PMF ℤ := mixture gaussian₁ fun t => gauss √(dev ^ 2 - g ^ 2) (μ + √(g ^ 2 - c ^ 2) * t)
theorem meas_soft {O : Type} [MeasurableSpace O] (c g dev : ℝ) {u : O → ℝ} (hu : Measurable u) :
    Meas fun y => soft c g dev (u y) :=
  meas_mix gaussian₁ (K := fun p : O × ℝ => gauss √(dev ^ 2 - g ^ 2) (u p.1 + √(g ^ 2 - c ^ 2) * p.2))
    (meas_gauss _ ((hu.comp measurable_fst).add (measurable_snd.const_mul _)))
theorem blur_apply {c g : ℝ} (h0 : 0 ≤ c) (h : c ≤ g) (dev μ : ℝ) (b : ℤ) :
    blurred g dev μ b = ∫⁻ z, soft c g dev (μ + c * z) b ∂gaussian₁ := by
  have m (x y : ℝ) : Meas fun t : ℝ => gauss √(dev ^ 2 - g ^ 2) (x + y * t) := meas_gauss _ (by fun_prop)
  have e : c ^ 2 + √(g ^ 2 - c ^ 2) ^ 2 = g ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ h0 h 2))]; ring
  have := normal_sum (f := fun x => gauss √(dev ^ 2 - g ^ 2) (μ + x) b) (meas_gauss _ (measurable_const_add μ) b) e
  refine (mix_apply _ (m μ g) b).trans (this.trans (lintegral_congr fun z => ?_))
  rw [soft, mix_apply _ (m _ _)]; simp only [add_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem lintegral_slots {P : Type} [Fintype P] {e : P → ι} (he : Injective e) {f : P → ℝ → ℝ≥0∞}
    (hf : ∀ x, Measurable (f x)) : ∫⁻ z, ∏ x, f x (z (e x)) ∂gaussian ι = ∏ x, ∫⁻ t, f x t ∂gaussian₁ := by
  have i : iIndepFun (fun (i : ι) (z : ι → ℝ) => z i) (gaussian ι) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun x (z : ι → ℝ) => f x (z (e x))) ((i.precomp he).comp f hf)
    fun x => (hf x).comp (measurable_pi_apply _)).trans (Finset.prod_congr rfl fun x _ => ?_)
  exact (measurePreserving_eval (fun _ : ι => gaussian₁) (e x)).lintegral_comp (hf x)
theorem pair_apply (p : PMF (Vec 5 ℤ)) (p' : PMF (Vec 6 ℤ)) (Z : Pair) :
    (p >>= fun a => p' >>= fun b => pure (a, b)) Z = p Z.1 * p' Z.2 := by
  show (p.bind fun a => p'.bind fun b => .pure (a, b)) Z = _
  rw [PMF.bind_apply, tsum_eq_single Z.1 fun a ha => by
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => by
      rw [PMF.pure_apply_of_ne _ _ fun h => ha (by rw [h]), mul_zero], mul_zero]]
  rw [PMF.bind_apply, tsum_eq_single Z.2 fun b hb => by rw [PMF.pure_apply_of_ne _ _ fun h => hb (by rw [h]), mul_zero],
    PMF.pure_apply_self, mul_one]

variable (W : ℝ × ℝ) (s : ℝ) (e : Place → ι) (dev : ℝ × ℝ) (u : RealPair)
def kernel (y : ι → ℝ) : PMF Pair := do
  pure (← each _ fun i => soft (W.1 * s) smoothing.1 dev.1 ((scaled W e y - u).1 i),
    ← each _ fun i => soft (W.2 * s) smoothing.2 dev.2 ((scaled W e y - u).2 i))
omit [Fintype ι] [DecidableEq ι] in
theorem meas_kernel : Meas (kernel W s e dev u) :=
  meas_bind (meas_each fun _ => meas_soft _ _ _ (((measurable_pi_apply _).const_mul _).sub_const _)) fun _ =>
    meas_bind (meas_each fun _ => meas_soft _ _ _ (((measurable_pi_apply _).const_mul _).sub_const _)) fun _ _ =>
      measurable_const
variable {W s e}
theorem blend_eq (he : Injective e) {I : Finset ι} (hI : ∀ x, e x ∈ I) (h1 : 0 ≤ W.1 * s ∧ W.1 * s ≤ smoothing.1)
    (h2 : 0 ≤ W.2 * s ∧ W.2 * s ≤ smoothing.2) (y : ι → ℝ) :
    noisyResponse dev (scaled W e y - u) = mixture (gaussian ι) fun z => kernel W s e dev u (restrict I (y + s • z)) := by
  ext Z
  let μ := scaled W e y - u
  let f : Place → ℝ → ℝ≥0∞ := Sum.elim (fun i t => soft (W.1 * s) smoothing.1 dev.1 (μ.1 i + W.1 * s * t) (Z.1 i))
    fun i t => soft (W.2 * s) smoothing.2 dev.2 (μ.2 i + W.2 * s * t) (Z.2 i)
  have hf : ∀ x, Measurable (f x) := Sum.rec (fun i => meas_soft _ _ _ (by fun_prop) _) fun i => meas_soft _ _ _ (by fun_prop) _
  have k (z : ι → ℝ) : kernel W s e dev u (restrict I (y + s • z)) Z = ∏ x, f x (z (e x)) := by
    rw [kernel, pair_apply, each_apply, each_apply, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_) <;>
      simp only [f, μ, scaled, restrict, hI, if_true, Sum.elim_inl, Sum.elim_inr, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> congr 2 <;> ring
  have m : Meas fun z : ι → ℝ => kernel W s e dev u (restrict I (y + s • z)) :=
    meas_comp (meas_kernel W s e dev u) (shown_meas I y s)
  rw [mix_apply _ m, lintegral_congr k, lintegral_slots he hf, noisyResponse, pair_apply, each_apply, each_apply,
    Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => blur_apply h1.1 h1.2 ..)
    (Finset.prod_congr rfl fun i _ => blur_apply h2.1 h2.2 ..)
end Graupel.Proof.Run
