import RimeCapped.Levers.Proof.Embed.Posterior
import RimeCapped.Levers.Proof.Copy.Lift
import RimeCapped.Levers.Proof.Plan
/-! # Game 12: the image of a piece on the grid is a sample of MLWE with a rounded secret -/
noncomputable section
namespace RimeCapped.Levers
namespace Embed
open Classical MeasureTheory ProbabilityTheory Real Common
open RimeCapped.Embed (Model measurable_mean' lintegral_mean)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} (D : Draws ρ) (w : Win) (B : Core.Caller ρ) (A : Mat)

/-- The chance on the early box, at a copy, a fraction, an image, a seed, samples and a tape. -/
def point (V φ : Centre) (t : Vec 6 Fq) (r : Rho) (s : ρ.Samples) (τ : Tape ρ) : ℝ≥0∞ :=
  law (Box.run true (copy ρ V φ τ) A (Sim.wins w (r, A) t (B ((r, A), s)))) (fun _ => none) True
/-- Its mean over the seed and the samples, and then over the tape. -/
def taped (V φ : Centre) (t : Vec 6 Fq) (τ : Tape ρ) : ℝ≥0∞ := mean (unif Rho) fun r => mean D.samples fun s => point w B A V φ t r s τ
def value (V φ : Centre) (t : Vec 6 Fq) : ℝ≥0∞ := ∫⁻ τ, taped D w B A V φ t τ ∂tapes ρ
theorem taped_le (V φ t τ) : taped D w B A V φ t τ ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one ..
theorem value_le (V φ t) : value D w B A V φ t ≤ 1 := (lintegral_mono (taped_le D w B A V φ t)).trans (by simp)
theorem ofReal_pr (V φ t τ) : ENNReal.ofReal (Pr do
    let a := (← sample (unif Rho), A)
    Box.run true (copy ρ V φ τ) A (Sim.wins w a t (B (a, ← sample D.samples)))) = taped D w B A V φ t τ := by
  rw [Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact (PMF.bind_apply ..).trans (tsum_congr fun _ => congrArg _ (PMF.bind_apply ..))

/-- The piece that the distinguisher draws and forgets, with its copy. -/
def model (ρ : Row) : Model Pair := ⟨ρ.piece, (2, 2), fun x => noisy ρ (real x), fun _ => centre ρ 0, le_rfl, le_rfl,
  fun _ => measurable_noisy ρ _, fun _ => measurable_centre ρ 0⟩

variable (hm : Measures) (fit : Fit ρ κ)
include hm fit
section
variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Centre} {τ : Ω → Tape ρ}
theorem measurable_point (hV : Measurable V) (hτ : Measurable τ) (φ t r s) : Measurable fun ω => point w B A (V ω) φ t r s (τ ω) :=
  have h : Measurable fun v : Centre × Tape ρ => point w B A v.1 φ t r s v.2 := hm ρ κ fit true A φ _ _
  h.fun_comp (hV.prodMk hτ)
theorem measurable_taped (hV : Measurable V) (hτ : Measurable τ) (φ t) : Measurable fun ω => taped D w B A (V ω) φ t (τ ω) :=
  measurable_mean' _ fun r => measurable_mean' _ fun s => measurable_point w B A hm fit hV hτ φ t r s
theorem measurable_value (hV : Measurable V) (φ t) : Measurable fun ω => value D w B A (V ω) φ t :=
  (measurable_taped D w B A hm fit (hV.fun_comp measurable_fst) measurable_snd φ t).lintegral_prod_right'
end

theorem toRounded_eq (f b) :
    toRounded D w B A f b = (model ρ).anew (fun _ V j => value D w B A V (fraction j) (b + image A (whole j))) f := by
  have e (x) (V : Centre) : (indep₂ (fun i => gauss 2 (1024 * (f.1 i + kept ρ.σ1 ρ.pool1 * V.1 i))) fun p =>
      gauss 2 (1024 * (f.2 p + kept ρ.σ2 ρ.pool2 * V.2 p))) = (model ρ).rounding x f V := by
    simp only [model, Model.rounding, JointTest.around, centre, mul_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_add]
  have n (x : Centre) : Measurable fun ω : Centre × Tape ρ => noisy ρ x ω.1 := (measurable_noisy ρ x).fun_comp measurable_fst
  have m (x : Pair) : Measurable fun ω : Centre × Tape ρ => mean ((model ρ).rounding 0 f (noisy ρ (real x) ω.1)) fun j =>
      taped D w B A (noisy ρ (real x) ω.1) (fraction j) (b + image A (whole j)) ω.2 :=
    (model ρ).measurable_rounded 0 measurable_const (n _) fun j => measurable_taped D w B A hm fit (n _) measurable_snd _ _
  simp only [toRounded, e 0, ofReal_pr]
  refine (lintegral_mean _ _ m).trans (congrArg _ (funext fun x => (lintegral_prod _ (m x).aemeasurable).trans ?_))
  exact lintegral_congr fun ω => lintegral_mean _ ((model ρ).rounding 0 f (noisy ρ (real x) ω))
    (g := fun τ j => taped D w B A (noisy ρ (real x) ω) (fraction j) (b + image A (whole j)) τ)
    fun j => measurable_taped D w B A hm fit measurable_const measurable_id' _ _

theorem copied_eq (img : Mat → Pair → PMF (Vec 6 Fq)) : copied D w B img = mean (unif Mat) fun A => mean ρ.piece fun x =>
    ∫⁻ ω, mean (img A x) (value D w B A (noisy ρ (real x) ω) (fraction x)) ∂standard := by
  rw [copied, mean_unif_prod, mean_comm]
  refine congrArg _ (funext fun A => (mean_comm ..).trans (congrArg _ (funext fun x => ?_)))
  have n : Measurable fun ω : Centre × Tape ρ => noisy ρ (real x) ω.1 := (measurable_noisy ρ _).fun_comp measurable_fst
  have m (t r s) := measurable_point w B A hm fit n measurable_snd (fraction x) t r s
  have e (t r s) : ENNReal.ofReal (onCopy A (real x) (fraction x) (Sim.wins w (r, A) t (B ((r, A), s))) fun _ => none) =
      ∫⁻ ω, point w B A (noisy ρ (real x) ω.1) (fraction x) t r s ω.2 ∂standard.prod (tapes ρ) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun _ => PMF.coe_le_one ..).trans (by simp)))
  simp only [e]
  refine Eq.trans ?_ (lintegral_mean _ _ (g := fun ω => value D w B A (noisy ρ (real x) ω) (fraction x))
    fun t => measurable_value D w B A hm fit (measurable_noisy ρ _) _ t).symm
  refine (congrArg _ (funext fun r => mean_comm ..)).trans ((mean_comm ..).trans (congrArg _ (funext fun t => ?_)))
  refine Eq.trans ?_ (lintegral_prod _ (measurable_taped D w B A hm fit n measurable_snd _ t).aemeasurable)
  exact ((lintegral_mean _ _ fun r => measurable_mean' _ (m t r)).trans
    (congrArg _ (funext fun r => lintegral_mean _ _ (m t r)))).symm

end Embed

open Common Levers.Embed in
open RimeCapped.Embed (Model measurable_mean' room lt_kept whole_add rest_add) in
theorem embedding_of (hm : Measures) : Embedding := by
  intro ρ κ fit grid D w B
  obtain ⟨s1, s2, -, -, -, h⟩ := fit.pieces
  obtain ⟨-, -, -, -, -, p1, p2⟩ := fit.shares
  rw [if_neg grid] at h
  obtain ⟨a1, b1, -, c1⟩ := room (lt_kept s1 p1 (h (ρ.σ1, ρ.ϑ1, ρ.pool1) (by simp)).2) le_rfl
  obtain ⟨a2, b2, -, c2⟩ := room (lt_kept s2 p2 (h (ρ.σ2, ρ.ϑ2, ρ.pool2) (by simp)).2) le_rfl
  rw [sub_self, mul_zero, add_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num] at c1 c2
  have m (A j t) := measurable_value D w B A hm fit measurable_id' (fraction j) t
  rw [keyTerm, if_neg grid]
  refine (model ρ).embed (a := (_, _)) (s := widths ρ) ⟨a1, a2, b1, b2, c1, c2⟩ whole_add
    (val := fun A _ V j => value D w B A V (fraction j)) (fun A _ V j r => congrArg _ (rest_add whole_add j r)) (fun A _ => m A)
    (fun _ _ _ _ _ => value_le ..) (toRounded_eq D w B · hm fit) fun img => (copied_eq D w B hm fit img).trans (congrArg _ (funext fun A => ?_))
  have e : ρ.piece = JointTest.around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ 0) := by
    simp only [Row.piece, if_neg grid, Gauss.gauss₂_eq, JointTest.around, start, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero]
  simp only [Model.drawn, model, e]
  exact posterior s1 s2 p1 p2 0 (fun V j => mean (img A j) (value D w B A V (fraction j))) fun j => measurable_mean' _ (m A j)
end RimeCapped.Levers
