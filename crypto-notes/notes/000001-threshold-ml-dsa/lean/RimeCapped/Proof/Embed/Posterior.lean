import RimeCapped.Statement.Bound
import Pingo.Game.Ramp.Round
/-! # The piece given its noisy copy

Given the copy V, a Gaussian piece on the grid around σ² y is exactly the grid Gaussian of variance σ̂² around σ̂² (y + V). -/
noncomputable section
namespace RimeCapped.Embed
open Classical MeasureTheory ProbabilityTheory Real Finset Common Common.Gauss
open JointTest (around)
open Pingo.Game.Ramp (measurable_around)
open scoped ENNReal
variable {X Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {n : ℕ}

instance (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold Common.normal; infer_instance
instance : IsProbabilityMeasure standard := by unfold standard; infer_instance
instance (ρ : Row) : IsProbabilityMeasure (tapes ρ) := by unfold tapes; infer_instance

theorem measurable_mean [Countable X] {κ : W → PMF X} (hκ : ∀ x, Measurable (κ · x)) {u : Ω → W} (hu : Measurable u)
    {g : Ω → X → ℝ≥0∞} (hg : ∀ x, Measurable (g · x)) : Measurable fun ω => mean (κ (u ω)) (g ω) :=
  Measurable.tsum fun x => ((hκ x).comp hu).mul (hg x)
theorem measurable_mean' [Countable X] (p : PMF X) {g : Ω → X → ℝ≥0∞} (hg : ∀ x, Measurable (g · x)) :
    Measurable fun ω => mean p (g ω) := Measurable.tsum fun x => (hg x).const_mul _
theorem lintegral_mean [Countable X] (μ : Measure Ω) (p : PMF X) {g : Ω → X → ℝ≥0∞} (hg : ∀ x, Measurable (g · x)) :
    ∫⁻ ω, mean p (g ω) ∂μ = mean p fun x => ∫⁻ ω, g ω x ∂μ := by
  unfold mean
  rw [lintegral_tsum fun x => ((hg x).const_mul _).aemeasurable]
  exact tsum_congr fun x => lintegral_const_mul _ (hg x)

/-- Drawing the hidden value x anew from its posterior κ (c V) keeps the joint law, if V x has the density L x over the law of S. -/
theorem resample [Countable X] (μ : Measure Ω) (p : PMF X) (V : X → Ω → W) (L : X → Ω → ℝ≥0∞) {S : Ω → W} {c : W → W} {κ : W → PMF X}
    (hL : ∀ x, Measurable (L x)) (hS : Measurable S) (hc : Measurable c) (hκ : ∀ x, Measurable (κ · x))
    (shift : ∀ x F, Measurable F → ∫⁻ ω, F (V x ω) ∂μ = ∫⁻ ω, L x ω * F (S ω) ∂μ)
    (bayes : ∀ ω, ∃ z, ∀ x, p x * L x ω = z * κ (c (S ω)) x) (F : W → X → ℝ≥0∞) (hF : ∀ x, Measurable (F · x)) :
    (mean p fun x => ∫⁻ ω, F (V x ω) x ∂μ) = mean p fun x => ∫⁻ ω, mean (κ (c (V x ω))) (F (V x ω)) ∂μ := by
  have key (G : W → X → ℝ≥0∞) (hG : ∀ x, Measurable (G · x)) :
      (mean p fun x => ∫⁻ ω, G (V x ω) x ∂μ) = ∫⁻ ω, mean p (fun x => L x ω * G (S ω) x) ∂μ :=
    (congrArg _ (funext fun x => shift x _ (hG x))).trans
      (lintegral_mean μ p (g := fun ω x => L x ω * G (S ω) x) fun x => (hL x).mul ((hG x).comp hS)).symm
  rw [key F hF, key (fun v _ => mean (κ (c v)) (F v)) fun _ => measurable_mean hκ hc hF]
  refine lintegral_congr fun ω => ?_
  obtain ⟨z, h⟩ := bayes ω
  have e (G : X → ℝ≥0∞) : (mean p fun x => L x ω * G x) = z * mean (κ (c (S ω))) G := by
    simp only [mean, ← mul_assoc, h, ← ENNReal.tsum_mul_left]
  rw [e, e, mean_const]

/-- The density of the standard normal law moved by m, over the standard normal law. -/
def tilt {k : ℕ} (m ω : Fin k → ℝ) : ℝ≥0∞ := ∏ i, .ofReal (exp (m i * ω i - m i ^ 2 / 2))
theorem measurable_tilt {k : ℕ} (m : Fin k → ℝ) : Measurable (tilt m) :=
  Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (by fun_prop)
theorem measurable_tilt₁ (m : Vec 5 ℝ) : Measurable fun ω : Centre => tilt m ω.1 :=
  Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (by fun_prop)
theorem measurable_tilt₂ (m : Vec 6 ℝ) : Measurable fun ω : Centre => tilt m ω.2 :=
  Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (by fun_prop)
theorem shift_normal (m : Vec n ℝ) {F : Vec n ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (m + ω) ∂normal n 1 = ∫⁻ ω, tilt m ω * F ω ∂normal n 1 := by
  have hφ : Measurable fun x : Vec n ℝ => ENNReal.ofReal (phi (fun _ => 1) (x - 0)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  have h1 : Measurable fun ω => F (m + ω) := hF.comp (by fun_prop)
  have h2 : Measurable fun ω => tilt m ω * F ω := (measurable_tilt m).mul hF
  rw [normal_eq_Gd, Gd_eq_withDensity _ fun _ => one_pos, lintegral_withDensity_eq_lintegral_mul _ hφ h1,
    lintegral_withDensity_eq_lintegral_mul _ hφ h2]
  refine Eq.trans ?_ (lintegral_add_left_eq_self _ m)
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply, ← mul_assoc, phi, tilt]
  congr 1
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (phi1_pos one_pos _).le, ENNReal.ofReal_prod_of_nonneg fun i _ => (phi1_pos one_pos _).le,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul (phi1_pos one_pos _).le, phi1, phi1, rho, rho, div_mul_eq_mul_div, ← exp_add]
  congr 3
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; ring
theorem shift_standard (m : Centre) {F : Centre → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (m + ω) ∂standard = ∫⁻ ω, tilt m.1 ω.1 * tilt m.2 ω.2 * F ω ∂standard := by
  have h0 : Measurable fun ω => F (m + ω) := hF.comp ((measurable_fst.const_add m.1).prodMk (measurable_snd.const_add m.2))
  have h1 := measurable_tilt₁ m.1
  have h2 := measurable_tilt₂ m.2
  have h3 : Measurable fun ω : Centre => tilt m.1 ω.1 * tilt m.2 ω.2 * F ω := (h1.mul h2).mul hF
  have h5 : Measurable fun a => ∫⁻ b, tilt m.2 b * F (a, b) ∂normal 6 1 := (h2.mul hF).lintegral_prod_right'
  rw [standard, lintegral_prod _ h0.aemeasurable, lintegral_prod _ h3.aemeasurable]
  have e (a : Vec 5 ℝ) : ∫⁻ b, F (a, m.2 + b) ∂normal 6 1 = ∫⁻ b, tilt m.2 b * F (a, b) ∂normal 6 1 :=
    shift_normal m.2 (F := fun b => F (a, b)) (hF.comp measurable_prodMk_left)
  refine (lintegral_congr fun a => e (m.1 + a)).trans ((shift_normal m.1 h5).trans ?_)
  refine lintegral_congr fun a => ?_
  have h4 : Measurable fun b => tilt m.2 b * F (a, b) := (measurable_tilt m.2).mul (hF.comp measurable_prodMk_left)
  exact (lintegral_const_mul _ h4).symm.trans (lintegral_congr fun b => (mul_assoc (tilt m.1 a) (tilt m.2 b) (F (a, b))).symm)

/-- The weight exp(b x - P x²/2). -/
def bell (P b : ℝ) (x : ℤ) : ℝ≥0∞ := .ofReal (exp (b * x - P * x ^ 2 / 2))
theorem bell_mul (P b P' b' : ℝ) (x : ℤ) : bell P b x * bell P' b' x = bell (P + P') (b + b') x := by
  rw [bell, bell, bell, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
theorem bell_prod {ι : Type} (S : Finset ι) (P b : ι → ℝ) (x : ℤ) : ∏ i ∈ S, bell (P i) (b i) x = bell (∑ i ∈ S, P i) (∑ i ∈ S, b i) x := by
  induction S using Finset.induction_on with
  | empty => simp [bell]
  | insert i S hi ih => rw [prod_insert hi, sum_insert hi, sum_insert hi, ih, bell_mul]
theorem gauss_eq_bell {s : ℝ} (hs : s ≠ 0) (u : ℝ) : ∃ z : ℝ≥0∞, z ≠ 0 ∧ z ≠ ⊤ ∧ ∀ x, gauss s u x = z * bell (1 / s ^ 2) (u / s ^ 2) x := by
  have t := theta_pos' hs u
  refine ⟨.ofReal (exp (-u ^ 2 / (2 * s ^ 2)) / theta s u), (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top, fun x => ?_⟩
  rw [gauss_apply hs, bell, ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← exp_add, rho]
  congr 3; field_simp; ring
/-- Completing the square at one coefficient. -/
theorem gauss_mul_bell {s s' u u' P b : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (hP : 1 / s' ^ 2 = 1 / s ^ 2 + P) (hb : u' / s' ^ 2 = u / s ^ 2 + b) :
    ∃ z : ℝ≥0∞, ∀ x, gauss s u x * bell P b x = z * gauss s' u' x := by
  obtain ⟨z, -, -, h⟩ := gauss_eq_bell hs u
  obtain ⟨z', h0, ht, h'⟩ := gauss_eq_bell hs' u'
  refine ⟨z / z', fun x => ?_⟩
  rw [h, h', mul_assoc, bell_mul, ← hP, ← hb, ← mul_assoc, ENNReal.div_mul_cancel h0 ht]

theorem kept_pos {σ pool : ℝ} (hσ : 0 < σ) (hp : 0 ≤ pool) : 0 < kept σ pool := by unfold kept; positivity
theorem bayes_part {k : ℕ} {σ pool : ℝ} (hσ : 0 < σ) (hp : 0 ≤ pool) (y ω : Fin k → ℝ) : ∃ z : ℝ≥0∞, ∀ x : Fin k → ℤ,
    (∏ i, gauss (1024 * σ) (1024 * (σ ^ 2 * y i)) (x i)) * tilt (√pool • fun i => (x i / 1024 : ℝ)) ω =
      z * ∏ i, gauss (1024 * √(kept σ pool)) (1024 * (kept σ pool * (y i + √pool * ω i))) (x i) := by
  have hk := kept_pos hσ hp
  have e : (1024 * √(kept σ pool)) ^ 2 = 1024 ^ 2 * kept σ pool := by rw [mul_pow, sq_sqrt hk.le]
  choose z h using fun i => gauss_mul_bell (s := 1024 * σ) (s' := 1024 * √(kept σ pool)) (u := 1024 * (σ ^ 2 * y i))
    (u' := 1024 * (kept σ pool * (y i + √pool * ω i))) (P := pool / 1024 ^ 2) (b := √pool * ω i / 1024) (by positivity) (by positivity)
    (by rw [e, kept]; field_simp) (by rw [e]; field_simp)
  refine ⟨∏ i, z i, fun x => ?_⟩
  rw [tilt, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => Eq.trans (congrArg _ ?_) (h i (x i))
  rw [bell, Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt hp]; congr 2; ring

variable (ρ : Row)
/-- The centre 2^10 σ² y of a piece before the copy shows, the centre 2^10 σ̂² (y + V) after it, and the widths 2^10 σ̂, in steps of the grid. -/
def start (y : Centre) : Centre := (fun i => 1024 * (ρ.σ1 ^ 2 * y.1 i), fun i => 1024 * (ρ.σ2 ^ 2 * y.2 i))
def centre (y V : Centre) : Centre :=
  (fun i => 1024 * (kept ρ.σ1 ρ.pool1 * (y.1 i + V.1 i)), fun i => 1024 * (kept ρ.σ2 ρ.pool2 * (y.2 i + V.2 i)))
def widths : ℝ × ℝ := (1024 * √(kept ρ.σ1 ρ.pool1), 1024 * √(kept ρ.σ2 ρ.pool2))
theorem measurable_centre (y : Centre) : Measurable (centre ρ y) := by unfold centre; fun_prop
theorem measurable_noisy (x : Centre) : Measurable (noisy ρ x) := by unfold noisy; fun_prop
variable {ρ}
/-- The vector √Π ω. -/
def stretch (ρ : Row) (ω : Centre) : Centre := (√ρ.pool1 • ω.1, √ρ.pool2 • ω.2)
theorem bayes (s1 : 0 < ρ.σ1) (s2 : 0 < ρ.σ2) (p1 : 0 ≤ ρ.pool1) (p2 : 0 ≤ ρ.pool2) (y ω : Centre) : ∃ z, ∀ x,
    around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y) x * (tilt (stretch ρ (real x)).1 ω.1 * tilt (stretch ρ (real x)).2 ω.2) =
      z * around (widths ρ) (centre ρ y (stretch ρ ω)) x := by
  obtain ⟨z1, h1⟩ := bayes_part s1 p1 y.1 ω.1
  obtain ⟨z2, h2⟩ := bayes_part s2 p2 y.2 ω.2
  refine ⟨z1 * z2, fun x => ?_⟩
  rw [around, around, indep₂_apply, indep₂_apply, mul_mul_mul_comm, mul_mul_mul_comm z1]
  simp only [stretch, real, start, centre, widths, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
/-- **The posterior of a piece.** -/
theorem posterior (s1 : 0 < ρ.σ1) (s2 : 0 < ρ.σ2) (p1 : 0 ≤ ρ.pool1) (p2 : 0 ≤ ρ.pool2) (y : Centre) (F : Centre → Pair → ℝ≥0∞)
    (hF : ∀ x, Measurable (F · x)) :
    (mean (around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y)) fun x => ∫⁻ ω, F (noisy ρ (real x) ω) x ∂standard) =
      mean (around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y)) fun x =>
        ∫⁻ ω, mean (around (widths ρ) (centre ρ y (noisy ρ (real x) ω))) (F (noisy ρ (real x) ω)) ∂standard := by
  have hS : Measurable (stretch ρ) := by unfold stretch; fun_prop
  have e (x ω : Centre) : noisy ρ x ω = stretch ρ (stretch ρ x + ω) := by
    simp only [noisy, stretch, Prod.fst_add, Prod.snd_add, smul_add, smul_smul, mul_self_sqrt p1, mul_self_sqrt p2]
  have w1 : (widths ρ).1 ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.2 (kept_pos s1 p1)).ne'
  have w2 : (widths ρ).2 ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.2 (kept_pos s2 p2)).ne'
  refine resample standard _ (fun x ω => noisy ρ (real x) ω) (fun x ω => tilt (stretch ρ (real x)).1 ω.1 * tilt (stretch ρ (real x)).2 ω.2)
    (fun x => (measurable_tilt₁ _).mul (measurable_tilt₂ _)) hS (measurable_centre ρ y) (measurable_around w1 w2) (fun x G hG => ?_)
    (bayes s1 s2 p1 p2 y) F hF
  simp only [e]
  exact shift_standard _ (hG.comp hS)
end RimeCapped.Embed
