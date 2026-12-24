import RimeCapped.Levers.Proof.Any.Embed.Posterior
import RimeCapped.Levers.Proof.Any.Plan
import RimeCapped.Levers.Proof.Copy.Lift
import RimeCapped.Proof.Any.Embed.Embedding
/-! # Any T of N, Game 12: the image of the hidden piece is a sample of MLWE with a rounded secret -/
noncomputable section
namespace RimeCapped.Levers.Any
namespace Embed
open Classical MeasureTheory ProbabilityTheory Real Common Levers.Embed
open RimeCapped.Embed (Model measurable_mean' lintegral_mean)
open RimeCapped.Any (nearest)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} (D : Draws G) (w : Win) (B : Core.Caller G) (A : Mat) (k : Key G)

instance : IsProbabilityMeasure (tapes G) := by unfold tapes; infer_instance
/-- The chance on the early box, at a shown key, a copy, a fraction, an image, a seed, samples and a tape. -/
def point (V φ : Centre) (t : Vec 6 Fq) (r : Rho) (s : Checks G) (τ : Tape G) : ℝ≥0∞ :=
  law (Box.run true (copy G V φ τ) A (Sim.wins w (r, A) k t (B ((r, A), k, s)))) (fun _ => none) True
/-- Its mean over the seed and the samples, and then over the tape. -/
def taped (V φ : Centre) (t : Vec 6 Fq) (τ : Tape G) : ℝ≥0∞ := mean (unif Rho) fun r => mean D.checks fun s => point w B A k V φ t r s τ
def value (V φ : Centre) (t : Vec 6 Fq) : ℝ≥0∞ := ∫⁻ τ, taped D w B A k V φ t τ ∂tapes G
theorem taped_le (V φ t τ) : taped D w B A k V φ t τ ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one ..
theorem value_le (V φ t) : value D w B A k V φ t ≤ 1 := (lintegral_mono (taped_le D w B A k V φ t)).trans (by simp)
theorem ofReal_pr (V φ t τ) : ENNReal.ofReal (Pr do
    let a := (← sample (unif Rho), A)
    Box.run true (copy G V φ τ) A (Sim.wins w a k t (B (a, k, ← sample D.checks)))) = taped D w B A k V φ t τ := by
  rw [Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact (PMF.bind_apply ..).trans (tsum_congr fun _ => congrArg _ (PMF.bind_apply ..))

variable (fit : Fit G κ ℓ)
include fit in
theorem kept_le {σ pool : ℝ} (hσ : 0 < σ) (hp : 0 ≤ pool) : kept σ (holders G * pool) ≤ posterior G σ pool := by
  have := precision_pos fit
  exact inv_anti₀ (by positivity) (add_le_add (div_le_div_of_nonneg_right (precision_le fit) (sq_nonneg _)) le_rfl)
include fit in
theorem two_le_spread {σ pool : ℝ} (hσ : 0 < σ) (hp : 0 ≤ pool) : 2 ≤ spread G σ pool :=
  le_sqrt_of_sq_le (by linarith [kept_le fit hσ hp])
/-- The key that the distinguisher draws, with the copy of its hidden piece. -/
def model : Model (Key G) := ⟨D.mixed, (spread G G.σ1 G.ρ.pool1, spread G G.σ2 G.ρ.pool2), fun k => noisy (given G) (real (k.piece G.C)),
  fun k => centre (given G) (scaled G k.evidence), two_le_spread fit fit.widths.1 fit.row.1.shares.2.2.2.2.2.1,
  two_le_spread fit fit.widths.2.1 fit.row.1.shares.2.2.2.2.2.2, fun _ => measurable_noisy _ _, fun _ => measurable_centre _ _⟩

variable (hm : Measures)
include hm fit
section
variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Centre} {τ : Ω → Tape G}
theorem measurable_point (hV : Measurable V) (hτ : Measurable τ) (φ t r s) : Measurable fun ω => point w B A k (V ω) φ t r s (τ ω) :=
  have h : Measurable fun v : Centre × Tape G => point w B A k v.1 φ t r s v.2 := hm G κ ℓ fit true A φ _ _
  h.fun_comp (hV.prodMk hτ)
theorem measurable_taped (hV : Measurable V) (hτ : Measurable τ) (φ t) : Measurable fun ω => taped D w B A k (V ω) φ t (τ ω) :=
  measurable_mean' _ fun r => measurable_mean' _ fun s => measurable_point w B A k fit hm hV hτ φ t r s
theorem measurable_value (hV : Measurable V) (φ t) : Measurable fun ω => value D w B A k (V ω) φ t :=
  (measurable_taped D w B A k fit hm (hV.fun_comp measurable_fst) measurable_snd φ t).lintegral_prod_right'
end

theorem toRounded_eq (f b) : toRounded D w B A f b =
    (model D fit).anew (fun k V j => value D w B A k.shown V (near j) (b + image A (nearest j))) f := by
  have e (k : Key G) (V : Centre) : (indep₂ (fun i => gauss (spread G G.σ1 G.ρ.pool1)
      (1024 * (f.1 i + posterior G G.σ1 G.ρ.pool1 * (k.evidence.1 i / G.σ1 ^ 2 + V.1 i)))) fun p => gauss (spread G G.σ2 G.ρ.pool2)
      (1024 * (f.2 p + posterior G G.σ2 G.ρ.pool2 * (k.evidence.2 p / G.σ2 ^ 2 + V.2 p)))) = (model D fit).rounding k f V := by
    simp only [model, Model.rounding, JointTest.around, centre, scaled, (kept_given fit).1, (kept_given fit).2, mul_add (1024 : ℝ),
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have n (x : Centre) : Measurable fun ω : Centre × Tape G => noisy (pooled G) x ω.1 := (measurable_noisy _ x).fun_comp measurable_fst
  have m (k : Key G) : Measurable fun ω : Centre × Tape G =>
      mean ((model D fit).rounding k f (noisy (pooled G) (real (k.piece G.C)) ω.1)) fun j =>
        taped D w B A k.shown (noisy (pooled G) (real (k.piece G.C)) ω.1) (near j) (b + image A (nearest j)) ω.2 :=
    (model D fit).measurable_rounded k measurable_const (n _) fun j => measurable_taped D w B A _ fit hm (n _) measurable_snd _ _
  simp only [toRounded, e, ofReal_pr]
  refine (lintegral_mean _ _ m).trans (congrArg _ (funext fun k => (lintegral_prod _ (m k).aemeasurable).trans ?_))
  exact lintegral_congr fun ω => lintegral_mean _ ((model D fit).rounding k f (noisy (pooled G) (real (k.piece G.C)) ω))
    (g := fun τ j => taped D w B A k.shown (noisy (pooled G) (real (k.piece G.C)) ω) (near j) (b + image A (nearest j)) τ)
    fun j => measurable_taped D w B A _ fit hm measurable_const measurable_id' _ _

theorem copied_eq (img : Mat → Pair → PMF (Vec 6 Fq)) : copied D w B img = mean (unif Mat) fun A => mean D.mixed fun k =>
    ∫⁻ ω, mean (img A (k.piece G.C)) (value D w B A k.shown (noisy (pooled G) (real (k.piece G.C)) ω) (near (k.piece G.C))) ∂standard := by
  rw [copied, mean_unif_prod, mean_comm]
  refine congrArg _ (funext fun A => (mean_comm ..).trans (congrArg _ (funext fun k => ?_)))
  generalize k.piece G.C = x
  generalize k.shown = k
  have n : Measurable fun ω : Centre × Tape G => noisy (pooled G) (real x) ω.1 := (measurable_noisy _ _).fun_comp measurable_fst
  have m (t r s) := measurable_point w B A k fit hm n measurable_snd (near x) t r s
  have e (t r s) : ENNReal.ofReal (onCopy A (real x) (near x) (Sim.wins w (r, A) k t (B ((r, A), k, s))) fun _ => none) =
      ∫⁻ ω, point w B A k (noisy (pooled G) (real x) ω.1) (near x) t r s ω.2 ∂standard.prod (tapes G) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun _ => PMF.coe_le_one ..).trans (by simp)))
  simp only [e]
  refine Eq.trans ?_ (lintegral_mean _ _ (g := fun ω => value D w B A k (noisy (pooled G) (real x) ω) (near x))
    fun t => measurable_value D w B A k fit hm (measurable_noisy _ _) _ t).symm
  refine (congrArg _ (funext fun r => mean_comm ..)).trans ((mean_comm ..).trans (congrArg _ (funext fun t => ?_)))
  refine Eq.trans ?_ (lintegral_prod _ (measurable_taped D w B A k fit hm n measurable_snd _ t).aemeasurable)
  exact ((lintegral_mean _ _ fun r => measurable_mean' _ (m t r)).trans
    (congrArg _ (funext fun r => lintegral_mean _ _ (m t r)))).symm
end Embed

open Common Levers.Embed Any.Embed in
open RimeCapped.Embed (measurable_mean' room lt_kept rest_add) in
open RimeCapped.Any.Embed (nearest_add) in
theorem embedding_of (hm : Measures) : Embedding := by
  intro G κ ℓ fit grid D w B
  obtain ⟨s1, s2, -⟩ := fit.widths
  obtain ⟨-, -, -, -, -, p1, p2⟩ := fit.row.1.shares
  have h := fit.pieces
  rw [if_neg grid] at h
  obtain ⟨a1, b1, -, c1⟩ := room (lt_kept s1 (mul_nonneg (Nat.cast_nonneg _) p1)
    (h (G.σ1, G.ρ.ϑ1 * G.ρ.σ1 ^ 2, G.ρ.pool1) (by simp)).2) (kept_le fit s1 p1)
  obtain ⟨a2, b2, -, c2⟩ := room (lt_kept s2 (mul_nonneg (Nat.cast_nonneg _) p2)
    (h (G.σ2, G.ρ.ϑ2 * G.ρ.σ2 ^ 2, G.ρ.pool2) (by simp)).2) (kept_le fit s2 p2)
  have e : widths (given G) = (1024 * √(posterior G G.σ1 G.ρ.pool1), 1024 * √(posterior G G.σ2 G.ρ.pool2)) := by
    rw [widths, (kept_given fit).1, (kept_given fit).2]
  have m (A k j t) := measurable_value D w B A k fit hm measurable_id' (near j) t
  rw [keyTerm, if_neg grid]
  exact (model D fit).embed (a := (_, _)) (s := widths (given G)) (e ▸ ⟨a1, a2, b1, b2, c1, c2⟩) nearest_add
    (val := fun A k V j => value D w B A k.shown V (near j)) (fun A k V j r => congrArg _ (rest_add nearest_add j r)) (fun A k => m A _)
    (fun _ _ _ _ _ => value_le ..) (toRounded_eq D w B · fit hm) fun img => (copied_eq D w B fit hm img).trans (congrArg _ (funext fun A =>
      posterior_mixed D fit grid (fun k V j => mean (img A j) (value D w B A k V (near j))) fun k j => measurable_mean' _ (m A k j)))
end RimeCapped.Levers.Any
