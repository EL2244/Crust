import Common.HintMlwe.Proof.Inner
/-! # The real part and the mapped part as integrals of one function -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal MatrixOrder

set_option linter.unusedSectionVars false

namespace Common.Gauss.HintBlock

open Common.Gauss.OneHint

variable {n M : ℕ}

lemma mean_mono' {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : mean p f ≤ mean p g :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

lemma mean_const_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : mean p (fun a => c * f a) = c * mean p f := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => by ring

/-- The real part: the mean over secrets of the hints around `C s`. -/
theorem realBlock_eq {pw σ : ℝ} (hσ : σ ≠ 0) (o : Fin M → Out) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞) :
    realBlock n M pw σ o g = mean (each _ fun _ => gauss pw) fun s =>
      mean (each M fun i => each _ fun k => gauss σ ((scale (sampleInBall (o i)) s k : ℤ) : ℝ)) (g s) := by
  unfold realBlock
  congr 1
  funext s
  exact mean_each2_shift hσ (fun i => scale (sampleInBall (o i)) s) (g s)

/-- The integral of `Φ` against the real distribution of the secret and its noisy copy. -/
theorem realSide_eq {pw sg : ℝ} (hπ : pw ≠ 0) (o : Fin M → Out) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞)
    (S : Matrix (Idx M n) (Idx M n) ℝ) :
    ∫⁻ p, Φ o g S p.1 p.2 ∂realLaw (fun _ => pw) (fun _ => sg) = mean (each _ fun _ => gauss pw) fun s =>
      ∫⁻ y, Φ o g S s ((fun k => (s k : ℝ)) + y) ∂Gd 0 (fun _ : Fin (n * 256) => sg) := by
  have hT : Measurable fun x : (Fin (n * 256) → ℤ) × (Fin (n * 256) → ℝ) => (x.1, fun i => (x.1 i : ℝ) + x.2 i) :=
    measurable_from_prod_countable_right fun s => by fun_prop
  have hm : Measurable fun a : (Fin (n * 256) → ℤ) × (Fin (n * 256) → ℝ) =>
      Φ o g S a.1 (fun i => (a.1 i : ℝ) + a.2 i) := (measurable_Φ o g S).comp hT
  rw [realLaw, lintegral_map (measurable_Φ o g S) hT]
  change ∫⁻ a : (Fin (n * 256) → ℤ) × (Fin (n * 256) → ℝ), Φ o g S a.1 (fun i => (a.1 i : ℝ) + a.2 i) ∂_ = _
  rw [lintegral_prod _ hm.aemeasurable, show (each (n * 256) fun _ => gauss pw) =
    each (n * 256) fun i => gauss ((fun _ => pw) i) ((0 : Fin (n * 256) → ℝ) i) from rfl,
    mean_each_gauss (s := fun _ => pw) (fun _ => hπ) 0]
  rfl

lemma normal_eq (a : ℝ) : normal n a = Gd 0 (fun _ : Fin (n * 256) => a) := by
  unfold normal Gd
  congr 1
  funext i
  congr 1
  apply NNReal.eq
  rw [Real.toNNReal_of_nonneg (sq_nonneg a)]
  rfl

lemma lintegral_sim {ι : Type} [Fintype ι] [DecidableEq ι] (sg a : ι → ℝ) {sm : ι → ℝ} (hsm : ∀ i, 0 < sm i)
    {Ψ : (ι → ℤ) × (ι → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ p ∂simLaw sg a sm = ∫⁻ e, ∫⁻ j, Ψ (rnd e + j, hOf sg a (frac e) j) ∂D sm (frac e) ∂Gd 0 a := by
  have := isMarkov_draw hsm
  have hT : Measurable fun x : (ι → ℝ) × (ι → ℤ) => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2) :=
    ((measurable_rnd.comp measurable_fst).add measurable_snd).prodMk
      ((measurable_hOf sg a).comp ((measurable_frac.comp measurable_fst).prodMk measurable_snd))
  rw [simLaw, lintegral_map hΨ hT, ejLaw, Measure.lintegral_compProd
    (f := fun x : (ι → ℝ) × (ι → ℤ) => Ψ (rnd x.1 + x.2, hOf sg a (frac x.1) x.2)) (hΨ.comp hT)]
  rfl

/-- The integral of `Φ` against the simulated distribution. -/
theorem mapped_eq {pw σ B a sg : ℝ} (hsm : 0 < √(pw ^ 2 - a ^ 2)) (hsg : sg ^ 2 = (σ ^ 2 - 4) / B)
    (o : Fin M → Out) (g : Vec n ℤ → (Fin M → Vec n ℤ) → ℝ≥0∞) :
    ∫⁻ e, block pw σ a B o (fun i => e i - round (e i)) (fun j z => g (fun i => round (e i) + j i) z) ∂normal n a =
      ∫⁻ p, Φ o g ((σ ^ 2 - 4) • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ))) p.1 p.2
        ∂simLaw (fun _ => sg) (fun _ => a) (fun _ => √(pw ^ 2 - a ^ 2)) := by
  rw [lintegral_sim _ _ (fun _ => hsm) (measurable_Φ o g _), normal_eq]
  refine lintegral_congr fun e => ?_
  rw [← mean_each_gauss (fun _ => hsm.ne')]
  have hh : ∀ j : Vec n ℤ, hOf (fun _ => sg) (fun _ => a) (frac e) j =
      fun k => ((j k : ℝ) - (e k - round (e k))) * ((σ ^ 2 - 4) / B) / a ^ 2 := fun j => by
    funext k
    simp only [hOf, frac, hsg]
  simp only [hh]
  rfl

end Common.Gauss.HintBlock
