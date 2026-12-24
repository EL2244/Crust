import LowerBounds.Squares.Proof.Gauss
import LowerBounds.Squares.Proof.Piece

/-!
# Few centres are far from a wide normal distribution

A finite mixture: run `r` has weight `W r`, label `L r` and centre `y r`, and is blurred by noise of variance `b`. A test
function that guesses the centre among the at most `M` that fit the label bounds the divergence of the total from
below. With the share of the last piece this gives the core inequality.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory InformationTheory Classical
open scoped ENNReal NNReal

variable {n Run A : Type*} [Fintype n] [Fintype Run] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Normal noise of variance `t * c i`. -/
def noise (c : n → ℝ≥0) (t : ℝ≥0) : Measure (n → ℝ) := normal fun i => t * c i

instance (c : n → ℝ≥0) (t : ℝ≥0) : IsProbabilityMeasure (noise c t) := by unfold noise; infer_instance

lemma noise_add (c : n → ℝ≥0) (s t : ℝ≥0) :
    ((noise c s).prod (noise c t)).map (fun p => p.1 + p.2) = noise c (s + t) := by
  rw [noise, noise, normal_add, noise]
  congr 1; funext i; simp [add_mul]

lemma noise_zero (c : n → ℝ≥0) : noise c 0 = Measure.dirac 0 := by
  rw [← normal_zero, noise]
  congr 1; funext i; simp

/-- A sum over the runs with a given label. -/
def mix {G : Type*} (L : Run → A) (g : Run → G → ℝ≥0∞) (p : A × G) : ℝ≥0∞ := ∑ r, if L r = p.1 then g r p.2 else 0

lemma measurable_mix {G : Type*} [MeasurableSpace G] (L : Run → A) {g : Run → G → ℝ≥0∞} (hg : ∀ r, Measurable (g r)) :
    Measurable (mix L g) :=
  Finset.measurable_sum _ fun r _ => Measurable.ite
    (measurable_fst (MeasurableSet.of_discrete (s := {s | L r = s}))) ((hg r).comp measurable_snd) measurable_const

lemma lintegral_mix {G : Type*} [MeasurableSpace G] (ρ : Measure G) [SFinite ρ] (L : Run → A) {g : Run → G → ℝ≥0∞}
    (hg : ∀ r, Measurable (g r)) {φ : A × G → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, mix L g p * φ p ∂(Measure.count : Measure A).prod ρ = ∑ r, ∫⁻ x, g r x * φ (L r, x) ∂ρ := by
  have m1 : Measurable fun p => mix L g p * φ p := (measurable_mix L hg).mul hφ
  rw [lintegral_prod _ m1.aemeasurable, lintegral_count, tsum_fintype]
  have : ∀ s, ∫⁻ x, mix L g (s, x) * φ (s, x) ∂ρ = ∑ r, if L r = s then ∫⁻ x, g r x * φ (L r, x) ∂ρ else 0 := by
    intro s
    simp only [mix, Finset.sum_mul]
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with h
      · rw [h]
      · simp
    · intro r _
      have := hg r
      split_ifs <;> fun_prop
  simp_rw [this]
  rw [Finset.sum_comm]
  simp

variable (W : Run → ℝ) (L : Run → A) (y : Run → n → ℝ) (a b : A → n → ℝ≥0) (c : n → ℝ≥0) (h : ℝ≥0)

/-- The density of centre plus noise against the normal distribution of variance `c`, label by label. -/
def dens : A × (n → ℝ) → ℝ≥0∞ :=
  mix L fun r x => ENNReal.ofReal (W r * Real.exp (ellN (y r) (b (L r)) c x))

/-- The variance of the total around its centre. -/
def beta (s : A) (i : n) : ℝ≥0 := (1 + h) * c i * b s i / (c i + h * a s i)

/-- The centre of the total. -/
def centre (s : A) (x : n → ℝ) (i : n) : ℝ := (1 + h) * c i / (c i + h * a s i) * x i

/-- The logarithm of the factor by which a pass reweights a nonce. -/
def gain (s : A) (x : n → ℝ) : ℝ :=
  ∑ i, (h * x i ^ 2 / (2 * (c i + h * a s i)) - Real.log ((c i + h * a s i) / c i) / 2)

/-- The divergence of the total, for a known centre, from the normal distribution of variance `(1 + h) c`. -/
def score (s : A) (x : n → ℝ) : ℝ :=
  ∑ i, (Real.log ((c i + h * a s i) / b s i) / 2 - 1 / 2 + b s i / (2 * (c i + h * a s i)) +
    (1 + h) * c i * x i ^ 2 / (2 * (c i + h * a s i) ^ 2))

lemma measurable_dens : Measurable (dens W L y b c) := measurable_mix L fun r => by fun_prop

lemma smooth_dens_zero : smooth (noise c) (dens W L y b c) 0 = dens W L y b c := by
  funext p
  rw [smooth, noise_zero, lintegral_dirac]
  simp

variable {a b c h} (hb : ∀ s i, 0 < b s i) (hc : ∀ s i, a s i + b s i = c i)
include hb hc

lemma c_pos (s : A) (i : n) : 0 < c i := hc s i ▸ add_pos_of_nonneg_of_pos zero_le (hb s i)

lemma beta_pos (s : A) (i : n) : 0 < beta a b c h s i := by
  have := c_pos hb hc s i
  have := hb s i
  unfold beta; positivity

lemma ellN_split (s : A) (x z : n → ℝ) :
    ellN x (b s) c z = gain a c h s x + ellN (centre a c h s x) (beta a b c h s) (fun i => (1 + h) * c i) z := by
  simp only [ellN, gain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < b s i := hb s i
  have h2 : (0 : ℝ) < c i := c_pos hb hc s i
  have h3 : (0 : ℝ) ≤ a s i := (a s i).2
  have h4 : (0 : ℝ) ≤ h := h.2
  have h5 : (c i : ℝ) = a s i + b s i := by exact_mod_cast (hc s i).symm
  have e : ((1 + h) * c i : ℝ) / ((1 + h) * c i * b s i / (c i + h * a s i)) = (c i + h * a s i) / b s i := by
    field_simp
  simp only [ell, centre, beta]
  push_cast
  rw [e, Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h1.ne',
    Real.log_div (by positivity) h2.ne']
  generalize Real.log (c i) = l1, Real.log (b s i) = l2, Real.log (c i + h * a s i) = l3
  rw [h5]
  field_simp
  ring

lemma integral_ellN_centre (s : A) (x : n → ℝ) :
    ∫ z, ellN (centre a c h s x) (beta a b c h s) (fun i => (1 + h) * c i) z
      ∂normalAt (centre a c h s x) (beta a b c h s) = score a b c h s x := by
  rw [integral_ellN, score]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < b s i := hb s i
  have h2 : (0 : ℝ) < c i := c_pos hb hc s i
  have h3 : (0 : ℝ) ≤ a s i := (a s i).2
  have h4 : (0 : ℝ) ≤ h := h.2
  have e : ((1 + h) * c i : ℝ) / ((1 + h) * c i * b s i / (c i + h * a s i)) = (c i + h * a s i) / b s i := by
    field_simp
  simp only [centre, beta]
  push_cast
  rw [e]
  field_simp
  ring

variable {W} (hW : ∀ r, 0 ≤ W r)
include hW

lemma sumDist_dens : sumDist (noise c) Measure.count (dens W L y b c) (1 + h) 0 =
    ∑ r, ENNReal.ofReal (W r * Real.exp (gain a c h (L r) (y r))) •
      (normalAt (centre a c h (L r) (y r)) (beta a b c h (L r))).map (Prod.mk (L r)) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [sumDist, smooth_dens_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_dens W L y b c) hφ,
    lintegral_finsetSum_measure]
  simp only [Pi.mul_apply, dens]
  rw [lintegral_mix _ L (fun r => by fun_prop) hφ]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hT : ∀ i, 0 < (1 + h) * c i := fun i => by have := c_pos hb hc (L r) i; positivity
  rw [lintegral_smul_measure, lintegral_map hφ (by fun_prop),
    normalAt_eq_withDensity _ (beta_pos hb hc (L r)) hT,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop), noise]
  refine lintegral_congr fun x => ?_
  rw [ellN_split (h := h) hb hc, Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hW r) (Real.exp_pos _).le),
    mul_assoc]
  rfl

lemma finite_sumDist_dens : IsFiniteMeasure (sumDist (noise c) Measure.count (dens W L y b c) (1 + h) 0) := by
  rw [sumDist_dens L y hb hc hW]
  constructor
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.sum_lt_top.mpr fun r _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The decoder bound. -/
lemma decoder {M : ℕ} (hM : ∀ s, ((Finset.univ.filter fun r => L r = s).image y).card ≤ M) :
    ENNReal.ofReal (∑ r, W r * Real.exp (gain a c h (L r) (y r)) * (score a b c h (L r) (y r) - Real.log M)) ≤
      klDiv (sumDist (noise c) Measure.count (dens W L y b c) (1 + h) 0)
        ((sumDist (noise c) Measure.count (dens W L y b c) (1 + h) 0).fst.prod (noise c (1 + h))) := by
  have fin := finite_sumDist_dens (h := h) L y hb hc hW
  set Y : A → Finset (n → ℝ) := fun s => (Finset.univ.filter fun r => L r = s).image y with hY
  set e : A → (n → ℝ) → (n → ℝ) → ℝ :=
    fun s x => ellN (centre a c h s x) (beta a b c h s) (fun i => (1 + h) * c i) with he
  have em : ∀ s x, Measurable (e s x) := fun s x => measurable_ellN _ _ _
  set ψ : A × (n → ℝ) → ℝ := fun p => Real.log ((∑ x ∈ Y p.1, Real.exp (e p.1 x p.2)) / M) with hψ
  have ψs : ∀ s, Measurable fun z => ψ (s, z) := fun s => by
    have := em s
    simp only [hψ]; fun_prop
  have ψm : Measurable ψ := measurable_from_prod_countable_right ψs
  have mem : ∀ r, y r ∈ Y (L r) := fun r => Finset.mem_image.mpr ⟨r, by simp, rfl⟩
  have Mpos : ∀ r : Run, (1 : ℝ) ≤ M := fun r => by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, mem r⟩).trans_le (hM (L r))
  have low : ∀ r z, e (L r) (y r) z - Real.log M ≤ ψ (L r, z) := fun r z => by
    have h1 := Finset.single_le_sum (f := fun x => Real.exp (e (L r) x z)) (fun x _ => (Real.exp_pos _).le) (mem r)
    have h2 := Mpos r
    rw [hψ, Real.le_log_iff_exp_le (div_pos ((Real.exp_pos _).trans_le h1) (by linarith)), Real.exp_sub,
      Real.exp_log (by linarith)]
    gcongr
  have high : ∀ r z, ψ (L r, z) ≤ ∑ x ∈ Y (L r), |e (L r) x z| := fun r z => by
    have h1 := Finset.single_le_sum (f := fun x => Real.exp (e (L r) x z)) (fun x _ => (Real.exp_pos _).le) (mem r)
    have h2 := Mpos r
    rw [hψ, Real.log_le_iff_le_exp (div_pos ((Real.exp_pos _).trans_le h1) (by linarith)),
      div_le_iff₀ (by linarith)]
    calc _ ≤ ∑ _x ∈ Y (L r), Real.exp (∑ x ∈ Y (L r), |e (L r) x z|) :=
          Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ((le_abs_self _).trans
            (Finset.single_le_sum (f := fun x => |e (L r) x z|) (fun _ _ => abs_nonneg _) hx))
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          gcongr
          exact hM _
  have ψi : ∀ r, Integrable (fun z => ψ (L r, z)) (normalAt (centre a c h (L r) (y r)) (beta a b c h (L r))) := by
    intro r
    have i1 : ∀ x, Integrable (e (L r) x) (normalAt (centre a c h (L r) (y r)) (beta a b c h (L r))) :=
      fun x => integrable_ellN _ _ _ _ _
    refine integrable_of_le_of_le (ψs _).aestronglyMeasurable (ae_of_all _ (low r)) (ae_of_all _ (high r))
      ((i1 _).sub (integrable_const _)) (integrable_finsetSum _ fun x _ => (i1 x).abs)
  have ψi' : ∀ r, Integrable ψ (ENNReal.ofReal (W r * Real.exp (gain a c h (L r) (y r))) •
      (normalAt (centre a c h (L r) (y r)) (beta a b c h (L r))).map (Prod.mk (L r))) := fun r =>
    ((integrable_map_measure ψm.aestronglyMeasurable (by fun_prop)).mpr (ψi r)).smul_measure ENNReal.ofReal_ne_top
  have one : ∀ s, ∫⁻ z, ENNReal.ofReal (Real.exp (ψ (s, z))) ∂noise c (1 + h) ≤ 1 := by
    intro s
    rcases (Y s).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · simp [hψ, h0]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hx0⟩).trans_le (hM s)
    have hT : ∀ i, 0 < (1 + h) * c i := fun i => by have := c_pos hb hc s i; positivity
    have e1 : ∀ z, ENNReal.ofReal (Real.exp (ψ (s, z))) =
        (∑ x ∈ Y s, ENNReal.ofReal (Real.exp (e s x z))) * ENNReal.ofReal (1 / M) := fun z => by
      rw [hψ, Real.exp_log (div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x0, hx0⟩) (by linarith)),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le), mul_one_div]
    have e2 : ∀ x, ∫⁻ z, ENNReal.ofReal (Real.exp (e s x z)) ∂noise c (1 + h) = 1 := fun x => by
      have := congrArg (fun μ : Measure (n → ℝ) => μ Set.univ)
        (normalAt_eq_withDensity (centre a c h s x) (beta_pos (h := h) hb hc s) hT)
      simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this.symm
    have := em s
    simp_rw [e1]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_finsetSum _ fun x _ => by fun_prop]
    simp only [e2, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_one, mul_one_div,
      div_le_one (by linarith)]
    exact_mod_cast hM s
  set μ := sumDist (noise c) Measure.count (dens W L y b c) (1 + h) 0 with hμ
  have hμ' : μ = _ := sumDist_dens (h := h) L y hb hc hW
  have key := test_le_klDiv μ (μ.fst.prod (noise c (1 + h))) ψm
    (by rw [hμ']; exact integrable_finsetSum_measure.mpr fun r _ => ψi' r)
    (C := (μ.fst.prod (noise c (1 + h))).real Set.univ) measureReal_nonneg (by
      rw [lintegral_prod _ (by fun_prop), ofReal_measureReal, ← Set.univ_prod_univ, Measure.prod_prod]
      refine (lintegral_mono one).trans ?_
      simp)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  rw [add_sub_cancel_right, hμ', integral_finsetSum_measure fun r _ => ψi' r]
  refine Finset.sum_le_sum fun r _ => ?_
  have p0 := mul_nonneg (hW r) (Real.exp_pos (gain a c h (L r) (y r))).le
  rw [integral_smul_measure, integral_map (by fun_prop) ψm.aestronglyMeasurable, ENNReal.toReal_ofReal p0, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ p0
  have i1 : Integrable (e (L r) (y r)) (normalAt (centre a c h (L r) (y r)) (beta a b c h (L r))) :=
    integrable_ellN _ _ _ _ _
  refine le_trans (le_of_eq ?_) (integral_mono (i1.sub (integrable_const (Real.log M))) (ψi r) (low r))
  simp only [Pi.sub_apply]
  rw [integral_sub i1 (integrable_const _), he]
  simp only [integral_ellN_centre hb hc, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **The core inequality.** -/
theorem core {M : ℕ} (hM : ∀ s, ((Finset.univ.filter fun r => L r = s).image y).card ≤ M) (hh : 0 < h)
    (Ω : Measure (A × (n → ℝ))) [IsFiniteMeasure Ω] :
    ENNReal.ofReal (h / (1 + h) *
        ∑ r, W r * Real.exp (gain a c h (L r) (y r)) * (score a b c h (L r) (y r) - Real.log M)) ≤
      klDiv (pieceDist (noise c) Measure.count (dens W L y b c) 1 h 0) (Ω.prod (noise c h)) := by
  have fin := finite_sumDist_dens (h := h) L y hb hc hW
  have h1 := (decoder (h := h) L y hb hc hW hM).trans
    (last_piece Measure.count (noise_add c) (measurable_dens W L y b c) (noise_zero c) hh Ω)
  have hh' : (0 : ℝ) < h := hh
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : (h : ℝ) / (1 + h) * (1 + ((1 : ℝ≥0) : ℝ) / h) = 1 := by push_cast; field_simp; ring
  rw [this, ENNReal.ofReal_one, one_mul]

end LowerBounds.Squares

end
