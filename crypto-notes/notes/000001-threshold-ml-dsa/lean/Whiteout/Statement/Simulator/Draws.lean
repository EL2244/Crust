import Whiteout.Hints.Linear
import Whiteout.Hints.Phase
import Whiteout.Hints.Run
/-! # The draws of the simulator: hints from a noisy copy, and the copy from a sample of MLWE -/

section
open MeasureTheory ProbabilityTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `Cᵀ Γ⁻¹ u`, the share of a hint `u = C s + N(0, Γ)` in the scaled copy. -/
noncomputable def aMap (C : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (u : E κ) : E ι := mv (Cᵀ * Γ⁻¹) u

/-- The Gaussian with mean `M V` and covariance `S`. -/
noncomputable def linK (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) : Kernel (E ι) (E κ) :=
  gaussK (fun V => mv M V) (fun _ => S) (mv M).continuous.measurable (MeasM.const S)

instance (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) : IsMarkovKernel (linK M S) := by
  unfold linK; infer_instance

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H H' : Type} [MeasurableSpace H] [MeasurableSpace H']

/-- The data of a hint, read from a state: the matrix `C`, the covariance `Γ` and the kernel `K` that acts on the hint. -/
structure Step (ι κ H H' : Type) [Fintype κ] [MeasurableSpace H] [MeasurableSpace H'] where
  C : H → Matrix κ ι ℝ
  Γ : H → Matrix κ κ ℝ
  hC : MeasM C
  hΓ : MeasM Γ
  K : Kernel (H × E κ) H'
  markov : IsMarkovKernel K

instance (st : Step ι κ H H') : IsMarkovKernel st.K := st.markov

lemma measurable_aMap {C : H → Matrix κ ι ℝ} {Γ : H → Matrix κ κ ℝ} (hC : MeasM C) (hΓ : MeasM Γ)
    {u : H → E κ} (hu : Measurable u) : Measurable fun h => aMap (C h) (Γ h) (u h) :=
  measurable_mv (hC.transpose.mul hΓ.inv) hu

/-- Splits a hint off the scaled copy `V`, whose inverse covariance is `P`. The mean is `C P⁻¹ V` and the covariance is
`Γ - C P⁻¹ Cᵀ`. -/
noncomputable def Step.draw (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    Kernel (H × E ι) (E κ) :=
  gaussK (fun x => mv (st.C x.1 * (P x.1)⁻¹) x.2)
    (fun x => st.Γ x.1 - st.C x.1 * (P x.1)⁻¹ * (st.C x.1)ᵀ)
    (measurable_mv ((st.hC.mul hP.inv).comp measurable_fst) measurable_snd)
    ((st.hΓ.sub ((st.hC.mul hP.inv).mul st.hC.transpose)).comp measurable_fst)

instance (st : Step ι κ H H') (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    IsMarkovKernel (st.draw P hP) := by unfold Step.draw; infer_instance

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]

/-- A chance of acceptance. -/
structure Wt (H Y : Type) [MeasurableSpace H] [MeasurableSpace Y] where
  w : H × Y → ℝ≥0∞
  meas : Measurable w
  le_one : ∀ p, w p ≤ 1

/-- The chance that one draw is accepted. -/
noncomputable def mass (T : Kernel H Y) (a : Wt H Y) (h : H) : ℝ≥0∞ := ∫⁻ y, a.w (h, y) ∂(T h)

lemma mass_le_one (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) (h : H) : mass T a h ≤ 1 := by
  refine (lintegral_mono fun y => a.le_one (h, y)).trans ?_
  simp

lemma measurable_mass (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) : Measurable (mass T a) :=
  a.meas.lintegral_kernel_prod_right'

lemma measurable_normDensity (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) :
    Measurable (Function.uncurry fun h y =>
      if mass T a h = 0 then 1 else (mass T a h)⁻¹ * a.w (h, y)) := by
  have hm : Measurable fun p : H × Y => mass T a p.1 := (measurable_mass T a).comp measurable_fst
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const (hm.inv.mul a.meas)

/-- The distribution of the first accepted draw. If no draw can be accepted, it is the distribution of one draw. -/
noncomputable def normW (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) : Kernel H Y :=
  T.withDensity fun h y => if mass T a h = 0 then 1 else (mass T a h)⁻¹ * a.w (h, y)

lemma lintegral_normW (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) {h : H}
    (hm : mass T a h ≠ 0) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(normW T a h) = (mass T a h)⁻¹ * ∫⁻ y, a.w (h, y) * f y ∂(T h) := by
  rw [normW, Kernel.lintegral_withDensity _ (measurable_normDensity T a) _ hf]
  simp only [if_neg hm, mul_assoc]
  exact lintegral_const_mul _ ((a.meas.comp measurable_prodMk_left).mul hf)

instance (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) : IsMarkovKernel (normW T a) := by
  refine ⟨fun h => ⟨?_⟩⟩
  rw [← lintegral_one]
  by_cases hm : mass T a h = 0
  · rw [normW, Kernel.lintegral_withDensity _ (measurable_normDensity T a) _ measurable_const]
    simp [hm]
  · rw [lintegral_normW T a hm measurable_const]
    simp only [mul_one]
    exact ENNReal.inv_mul_cancel hm (ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one T a h))

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H A Z : Type} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Z]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- A selection: the coins of a draw, the data of its hint, the map to its commitment and the chance of acceptance. -/
structure Sel (ι κ H A Z G : Type) [Fintype κ] [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableSpace Z] [MeasurableSpace G] where
  mu : Kernel H A
  markov : IsMarkovKernel mu
  st : Step ι κ (H × A) Z
  π : (H × A) × Z → G
  hπ : Measurable π
  acc : Wt (H × A) G

instance (σ : Sel ι κ H A Z G) : IsMarkovKernel σ.mu := σ.markov

/-- The chance of acceptance, read from the coins and the commitment. -/
noncomputable def Sel.wReal (σ : Sel ι κ H A Z G) : Wt H (A × (E κ × Z)) where
  w p := σ.acc.w ((p.1, p.2.1), σ.π ((p.1, p.2.1), p.2.2.2))
  meas := σ.acc.meas.comp (Measurable.prodMk (by fun_prop) (σ.hπ.comp (by fun_prop)))
  le_one _ := σ.acc.le_one _

/-- One draw: the coins, a hint split off the copy, and its rounding. It does not read the secret. -/
noncomputable def Sel.trySim (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    Kernel (H × E ι) (A × (E κ × Z)) :=
  σ.mu.comap Prod.fst measurable_fst ⊗ₖ
    ((σ.st.draw (fun x => P x.1) (hP.comp measurable_fst)).comap
        (fun x : (H × E ι) × A => ((x.1.1, x.2), x.1.2)) (by fun_prop) ⊗ₖ
      σ.st.K.comap (fun x : ((H × E ι) × A) × E κ => ((x.1.1.1, x.1.2), x.2)) (by fun_prop))

instance (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    IsMarkovKernel (σ.trySim P hP) := by unfold Sel.trySim; infer_instance

/-- The same chance, on states with a copy. -/
noncomputable def Sel.wSim (σ : Sel ι κ H A Z G) : Wt (H × E ι) (A × (E κ × Z)) where
  w p := σ.wReal.w (p.1.1, p.2)
  meas := σ.wReal.meas.comp (by fun_prop)
  le_one _ := σ.wReal.le_one _

/-- The first accepted draw. -/
noncomputable def Sel.openSim (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    Kernel (H × E ι) (A × (E κ × Z)) := normW (σ.trySim P hP) σ.wSim

instance (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (hP : MeasM P) :
    IsMarkovKernel (σ.openSim P hP) := by unfold Sel.openSim; infer_instance

/-- Stores the draw and takes its hint out of the copy. -/
noncomputable def Sel.dec (σ : Sel ι κ H A Z G) (y : (H × E ι) × (A × (E κ × Z))) :
    (H × (A × (E κ × Z))) × E ι :=
  ((y.1.1, y.2), y.1.2 - aMap (σ.st.C (y.1.1, y.2.1)) (σ.st.Γ (y.1.1, y.2.1)) y.2.2.1)

lemma Sel.measurable_dec (σ : Sel ι κ H A Z G) : Measurable σ.dec :=
  Measurable.prodMk (by fun_prop) ((measurable_snd.comp measurable_fst).sub
    (measurable_aMap (σ.st.hC.comp (by fun_prop)) (σ.st.hΓ.comp (by fun_prop)) (by fun_prop)))

/-- What an opening shows: the coins and the commitment. -/
noncomputable def Sel.shown (σ : Sel ι κ H A Z G) (x : H × (A × (E κ × Z))) : (H × A) × G :=
  ((x.1, x.2.1), σ.π ((x.1, x.2.1), x.2.2.2))

lemma Sel.measurable_shown (σ : Sel ι κ H A Z G) : Measurable σ.shown :=
  Measurable.prodMk (by fun_prop) (σ.hπ.comp (by fun_prop))

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
variable {X U W J : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W] [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

lemma measurable_eval_at {S : Type} [MeasurableSpace S] {w : S → J → W} {j : S → J}
    (hw : Measurable w) (hj : Measurable j) : Measurable fun p => w p (j p) := by
  have : Measurable fun q : (J → W) × J => q.1 q.2 :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact this.comp (hw.prodMk hj)

lemma measurable_update_at {S : Type} [MeasurableSpace S] {w : S → J → W} {j : S → J} {a : S → W}
    (hw : Measurable w) (hj : Measurable j) (ha : Measurable a) :
    Measurable fun p => Function.update (w p) (j p) (a p) := by
  have : Measurable fun q : ((J → W) × W) × J => Function.update q.1.1 q.2 q.1.2 :=
    measurable_from_prod_countable_left fun i => measurable_upd i
  exact this.comp ((hw.prodMk ha).prodMk hj)

/-- Runs `T` on the view, one slot and the rest, and writes the slot back. -/
noncomputable def liftSlot (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) : Kernel (X × ((J → W) × U)) (X × ((J → W) × U)) :=
  (Kernel.id ×ₖ T.comap (fun p : X × ((J → W) × U) => (p.1, (p.2.1 (slot p.1), p.2.2)))
      (measurable_fst.prodMk ((measurable_eval_at (by fun_prop) (hslot.comp measurable_fst)).prodMk
        (by fun_prop)))).map
    (fun q => (q.2.1, (Function.update q.1.2.1 (slot q.1.1) q.2.2.1, q.2.2.2)))

lemma measurable_writeBack {slot : X → J} (hslot : Measurable slot) :
    Measurable fun q : (X × ((J → W) × U)) × (X × (W × U)) =>
      (q.2.1, (Function.update q.1.2.1 (slot q.1.1) q.2.2.1, q.2.2.2)) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (measurable_update_at (by fun_prop) (hslot.comp (by fun_prop)) (by fun_prop)) (by fun_prop))

instance (slot : X → J) (hslot : Measurable slot) (T : Kernel (X × (W × U)) (X × (W × U)))
    [IsMarkovKernel T] : IsMarkovKernel (liftSlot slot hslot T) := by
  unfold liftSlot
  exact Kernel.IsMarkovKernel.map _ (measurable_writeBack hslot)

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Adds the noise that fills the covariance up to the widths `sg`, and rounds. -/
noncomputable def drawK (α : ℝ) (sg : ι → ℝ) (Γ : Matrix ι ι ℝ) : Kernel (E ι) (ι → ℤ) :=
  RR α ∘ₖ linK 1 ((diagonal fun i => sg i ^ 2) - Γ - α ^ 2 • 1)

lemma isMarkovKernel_drawK {α : ℝ} (hα : 0 < α) (sg : ι → ℝ) (Γ : Matrix ι ι ℝ) :
    IsMarkovKernel (drawK α sg Γ) := by
  have := isMarkovKernel_RR (ι := ι) hα
  unfold drawK; infer_instance

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof.Rounded
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The widths of the key, the copy, the MLWE secret and the rest: `1/a² = 1/p² + 1/sg²` and `sm² = p² - a²`. -/
structure Widths (p sg a sm : ℝ) : Prop where
  p_pos : 0 < p
  sg_pos : 0 < sg
  a_pos : 0 < a
  sm_pos : 0 < sm
  inv : 1 / a ^ 2 = 1 / p ^ 2 + 1 / sg ^ 2
  sm_sq : sm ^ 2 = p ^ 2 - a ^ 2

/-- The nearest integer vector. -/
noncomputable def rnd (e : ι → ℝ) : ι → ℤ := fun i => round (e i)

/-- The distance to the nearest integer vector. -/
noncomputable def frac (e : ι → ℝ) : ι → ℝ := fun i => e i - round (e i)

lemma measurable_rnd : Measurable (rnd (ι := ι)) := by
  unfold rnd
  refine Measurable.of_eval fun i => ?_
  simp only [round_eq]
  exact Int.measurable_floor.comp (by fun_prop)

lemma measurable_frac : Measurable (frac (ι := ι)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply i).sub
    ((measurable_of_countable fun n : ℤ => (n : ℝ)).comp ((measurable_pi_apply i).comp measurable_rnd))

/-- A discrete Gaussian around the fraction. -/
noncomputable def drawJ (sm : ι → ℝ) : Kernel (ι → ℝ) (ι → ℤ) where
  toFun f := D sm f
  measurable' := measurable_D sm

/-- The noisy copy `(j - f) sg² / a²`. -/
noncomputable def hOf (sg a : ι → ℝ) (f : ι → ℝ) (j : ι → ℤ) : ι → ℝ :=
  fun i => ((j i : ℝ) - f i) * sg i ^ 2 / a i ^ 2

lemma measurable_cast_apply (i : ι) : Measurable fun j : ι → ℤ => (j i : ℝ) :=
  measurable_of_countable _

lemma measurable_hOf (sg a : ι → ℝ) : Measurable fun x : (ι → ℝ) × (ι → ℤ) => hOf sg a x.1 x.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold hOf
  have : Measurable fun x : (ι → ℝ) × (ι → ℤ) => (x.2 i : ℝ) :=
    (measurable_cast_apply i).comp measurable_snd
  exact ((this.sub (by fun_prop)).mul_const _).div_const _

/-- A real Gaussian `e`, and `j` drawn from its fraction. -/
noncomputable def ejLaw (a sm : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℤ)) :=
  Gd 0 a ⊗ₘ (drawJ sm).comap frac measurable_frac

/-- The secret `round e + j` with its noisy copy. -/
noncomputable def simLaw (sg a sm : ι → ℝ) : Measure ((ι → ℤ) × (ι → ℝ)) :=
  (ejLaw a sm).map fun x => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2)

lemma isMarkov_draw {sm : ι → ℝ} (hs : ∀ i, 0 < sm i) : IsMarkovKernel (drawJ sm) :=
  ⟨fun f => isProbabilityMeasure_D hs f⟩

section
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]

/-- From a sample of MLWE with its fraction to a key vector and a noisy copy of the secret. -/
noncomputable def mapK (Abar : (ι → ℤ) →+ G) (sg a sm : ι → ℝ) (x : (ι → ℝ) × G) :
    Measure (G × (ι → ℝ)) :=
  (D sm x.1).map fun j => (x.2 + Abar j, hOf sg a x.1 j)

lemma measurable_sim (sg a : ι → ℝ) :
    Measurable fun x : (ι → ℝ) × (ι → ℤ) => (rnd x.1 + x.2, hOf sg a (frac x.1) x.2) :=
  ((measurable_rnd.comp measurable_fst).add measurable_snd).prodMk
    ((measurable_hOf sg a).comp ((measurable_frac.comp measurable_fst).prodMk measurable_snd))

end
end AdaptiveHints.Proof.Rounded
end
