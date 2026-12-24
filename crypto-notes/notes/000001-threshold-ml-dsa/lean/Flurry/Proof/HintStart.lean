import Flurry.Proof.HintWithin
import Common.Tools.GaussHintOne
import Common.Tools.GaussMeasure
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Dist
import Common.Tools.GaussHintLaw
import Common.Tools.GaussVec
import Common.Hardness
import Common.Tools.Mean
import Common.HintMlwe.Proof.Sample
import Common.HintMlwe.Proof.Sides
import Common.Oracle

/-! # The bridge: the first state, from the distribution of the secret and from a rounded continuous secret -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function Complex
open scoped ENNReal InnerProductSpace

open Common
namespace Flurry.Bridged
open Common.Gauss

theorem map_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (μ : E ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : (N μ S).map (app M) = N (app M μ) (M * S * Mᵀ) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (continuous_app M).measurable.aemeasurable (by fun_prop), char_app M μ hS,
    charFun_multivariateGaussian (psd_conj M hS)]
  have a : ⟪t, app M μ⟫_ℝ = t.ofLp ⬝ᵥ M *ᵥ μ.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  rw [a]

theorem lintegral_scaled {ι : Type} [Fintype ι] [DecidableEq ι] {P sg : ι → ℝ} (h : ∀ i, P i * sg i ^ 2 = 1)
    (s : E ι) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F (WithLp.toLp 2 fun i => P i * (s i + y i)) ∂Gd 0 sg = ∫⁻ V, F V ∂N (app (diagonal P) s) (diagonal P) := by
  have e : diagonal P * (diagonal fun i => sg i ^ 2) * (diagonal P)ᵀ = diagonal P := by
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => by rw [h i, one_mul])
  have m := map_one (diagonal P) s (posSemidef_diag_sq sg)
  rw [e] at m
  have c := hF.comp (continuous_app (diagonal P)).measurable
  rw [← m, lintegral_map hF (continuous_app _).measurable, lintegral_shift _ _ (F := fun u => F (app (diagonal P) u)) c,
    N_diag_eq_map, lintegral_map (f := fun u => F (app (diagonal P) (s + u))) (c.comp (by fun_prop)) (by fun_prop)]
  refine lintegral_congr fun y => congrArg F ?_
  ext i
  simp [mulVec_diagonal]

variable (M : Machine) (D : Hinted Prop) (real : Prop)

/-- The first precision. -/
def first : Place → ℝ := fun i => 1 / perBlock M.a1 M.a2 i ^ 2 - 1 / perBlock M.π1 M.π2 i ^ 2
/-- The distribution of the vector that the player gets. -/
def shown (A : Mat) (s : Pair) : PMF (Vec 6 Fq) := if real then pure (image A s) else unif _
/-- The simulator's value from the secret z and the one hint h on it. -/
def start (p : (Place → ℤ) × (Place → ℝ)) : ℝ≥0∞ := mean (unif Mat) fun A => mean (shown real A (pair p.1)) fun t =>
  bridged M (D A t) (fun _ => none) (diagonal (first M)) (WithLp.toLp 2 fun i => first M i * p.2 i)

theorem measurable_start : Measurable (start M D real) := by
  refine measurable_from_prod_countable_right fun z => ?_
  exact measurable_mean (g := fun (h : Place → ℝ) A => mean (shown real A (pair z)) fun t => bridged M (D A t)
    (fun _ => none) (diagonal (first M)) (WithLp.toLp 2 fun i => first M i * h i)) _ fun A =>
    measurable_mean _ fun t => (measurable_bridged M _ _ _).comp (by fun_prop)

theorem flat_pair (z : Place → ℤ) (i : Place) : flat (pair z) i = z i := by rcases i with i | i <;> rfl

theorem real_side {sg : Place → ℝ} (h : ∀ i, first M i * sg i ^ 2 = 1) (h1 : M.π1 ≠ 0) (h2 : M.π2 ≠ 0) :
    ∫⁻ p, start M D real p ∂OneHint.realLaw (perBlock M.π1 M.π2) sg = mean (gauss₂ M.π1 M.π2) fun s =>
      mean (unif Mat) fun A => mean (shown real A s) fun t => ∫⁻ V, bridged M (D A t) (fun _ => none)
        (diagonal (first M)) V ∂N (app (diagonal (first M)) (flat s)) (diagonal (first M)) := by
  have hT : Measurable fun x : (Place → ℤ) × (Place → ℝ) => (x.1, fun i => (x.1 i : ℝ) + x.2 i) :=
    measurable_from_prod_countable_right fun s => by fun_prop
  have hm := (measurable_start M D real).comp hT
  have e : ∀ G, mean (gauss₂ M.π1 M.π2) G = mean (around (perBlock M.π1 M.π2) 0) G := fun G => by
    rw [Gauss.mean_gauss₂, mean_around']; rfl
  rw [OneHint.realLaw, lintegral_map (measurable_start M D real) hT,
    lintegral_prod (fun x : (Place → ℤ) × (Place → ℝ) => start M D real (x.1, fun i => (x.1 i : ℝ) + x.2 i))
      hm.aemeasurable, e, mean_around (by rintro (i | i); exacts [h1, h2])]
  refine lintegral_congr fun z => ?_
  have m : ∀ A t, Measurable fun y : Place → ℝ => bridged M (D A t) (fun _ => none)
      (diagonal (first M)) (WithLp.toLp 2 fun i => first M i * (z i + y i)) :=
    fun A t => (measurable_bridged M _ _ _).comp (by fun_prop)
  refine (lintegral_mean _ _ (g := fun (y : Place → ℝ) A => mean (shown real A (pair z)) fun t => bridged M (D A t)
    (fun _ => none) (diagonal (first M)) (WithLp.toLp 2 fun i => first M i * (z i + y i)))
    fun A => measurable_mean _ fun t => m A t).trans (congrArg _ (funext fun A => ?_))
  rw [lintegral_mean _ _ fun t => m A t]
  refine congrArg _ (funext fun t => ?_)
  rw [← lintegral_scaled h _ (measurable_bridged M _ _ _)]
  simp only [flat_pair]

/-- The value of lift on a rounded continuous secret, in the real or the ideal case. -/
def run : ℝ≥0∞ := ∫⁻ e, mean (unif Mat) (fun A =>
    mean (shown real A (fun i => round (e.1 i), fun i => round (e.2 i)))
      (M.lift D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)))) ∂(normal 5 M.a1).prod (normal 6 M.a2)

theorem mean_shown (A : Mat) (r j : Pair) (g : Vec 6 Fq → ℝ≥0∞) :
    mean (shown real A (r + j)) g = mean (shown real A r) fun b => g (b + image A j) := by
  unfold shown
  split_ifs
  · rw [mean_pure', mean_pure', HintMlwe.image_add]; rfl
  · exact (mean_unif_equiv (Equiv.addRight (image A j)) g).symm

theorem sim_side {sg : Place → ℝ} (h : ∀ i, first M i * sg i ^ 2 = 1)
    (hsm : ∀ i, 0 < √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2)) :
    ∫⁻ p, start M D real p ∂OneHint.simLaw sg (perBlock M.a1 M.a2) (fun i => √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2)) =
      run M D real := by
  rw [HintBlock.lintegral_sim _ _ hsm (measurable_start M D real), run, HintBlock.normal_eq, HintBlock.normal_eq]
  have mp := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Place => ℝ)
    fun i => gaussianReal ((0 : Place → ℝ) i) (sq0 (perBlock M.a1 M.a2 i))
  rw [Gd, ← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun e => ?_
  set x : Place → ℝ := (MeasurableEquiv.sumPiEquivProdPi fun _ : Place => ℝ).symm e with hx
  have hf : OneHint.frac x = Sum.elim (fun i => e.1 i - round (e.1 i)) fun i => e.2 i - round (e.2 i) := by
    funext i; rcases i with i | i <;> rfl
  have hp : ∀ z : Place → ℤ, Sum.elim (pair z).1 (pair z).2 = z := fun z => by
    funext i; rcases i with i | i <;> rfl
  have := mean_around (fun i => (hsm i).ne') (OneHint.frac x) fun j =>
    start M D real (OneHint.rnd x + Sum.elim j.1 j.2, OneHint.hOf sg (perBlock M.a1 M.a2) (OneHint.frac x) (Sum.elim j.1 j.2))
  simp only [hp] at this
  rw [← this]
  unfold start Machine.lift
  rw [mean_comm]
  refine congrArg _ (funext fun A => ?_)
  rw [mean_comm, ← hf]
  refine congrArg _ (funext fun j => ?_)
  have hr : pair (OneHint.rnd x + Sum.elim j.1 j.2) = (fun i => round (e.1 i), fun i => round (e.2 i)) + j := rfl
  rw [hr, mean_shown]
  refine congrArg _ (funext fun b => congrArg _ (congrArg _ (funext fun i => ?_)))
  have := h i
  simp only [OneHint.hOf]
  rw [mul_div_assoc', mul_comm _ (sg i ^ 2), ← mul_assoc, this, one_mul]

end Flurry.Bridged
