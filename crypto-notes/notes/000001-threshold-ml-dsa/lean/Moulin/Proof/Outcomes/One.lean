import Moulin.Proof.Outcomes.Defs
open Shared

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

def ActsD.ofActs (A : Acts Y V) : ActsD Y V Unit :=
  ⟨A.v, A.supp, fun j a _ => A.g j a, fun j a _ x => A.p j a x⟩

theorem gateD_ofActs_iff {ρ bb Smax cap gb cb ρ0 : ℝ} (A : Acts Y V) :
    GateD ρ bb Smax cap gb cb ρ0 (ActsD.ofActs A) ↔ Gate ρ bb Smax cap gb cb ρ0 A := by
  constructor
  · intro h
    refine ⟨h.v_le, fun j a => ?_, fun j a => ?_, fun j a => ?_, fun j a x => h.nonneg j a () x,
      fun j a x => ?_, fun j a x hc hs => h.window j a () x hc hs,
      fun j a x hc hs => h.above_le j a () x hc hs, fun j a x hc hs => ?_⟩
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.g_pos j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.g_le j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.c_le j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.le_one j a x
    · have := h.above_ge j a x hc hs
      simp only [ActsD.ofActs, Fintype.sum_unique] at this
      exact this
  · intro h
    refine ⟨h.v_le, fun j a _ => (h.g_pos j a).le, fun j a => ?_, fun j a => ?_, fun j a => ?_,
      fun j a _ x => h.nonneg j a x, fun j a x => ?_, fun j a d x h0 => absurd h0 (h.g_pos j a).ne',
      fun j a d x hc hs => h.window j a x hc hs, fun j a d x hc hs => h.above_le j a x hc hs,
      fun j a x hc hs => ?_⟩
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.g_pos j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.g_le j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.c_le j a
    · simpa [ActsD.ofActs, Fintype.sum_unique] using h.le_one j a x
    · have := h.above_ge j a x hc hs
      simp only [ActsD.ofActs, Fintype.sum_unique]
      exact this

section Hist

variable {A₀ : Type} [MeasurableSpace A₀] {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

def hmap (f : X → Z) : ∀ n, Mldsa.Renyi.Hist A₀ (fun _ => X) n → Mldsa.Renyi.Hist A₀ (fun _ => Z) n
  | 0 => fun h : A₀ => h
  | n + 1 => fun h : Mldsa.Renyi.Hist A₀ (fun _ => X) n × X =>
      ((hmap f n h.1, f h.2) : Mldsa.Renyi.Hist A₀ (fun _ => Z) n × Z)

lemma measurable_hmap {f : X → Z} (hf : Measurable f) : ∀ n, Measurable (hmap (A₀ := A₀) f n)
  | 0 => measurable_id
  | n + 1 => by
    show Measurable fun h : Mldsa.Renyi.Hist A₀ (fun _ => X) n × X =>
      ((hmap f n h.1, f h.2) : Mldsa.Renyi.Hist A₀ (fun _ => Z) n × Z)
    exact ((measurable_hmap hf n).comp measurable_fst).prodMk (hf.comp measurable_snd)

theorem law_map (μ : Measure A₀) [IsFiniteMeasure μ] {f : X → Z} (hf : Measurable f)
    (k : ∀ t, Kernel (Mldsa.Renyi.Hist A₀ (fun _ => X) t) X) [∀ t, IsFiniteKernel (k t)]
    (k' : ∀ t, Kernel (Mldsa.Renyi.Hist A₀ (fun _ => Z) t) Z) [∀ t, IsFiniteKernel (k' t)]
    (hk : ∀ t h, k' t (hmap f t h) = (k t h).map f) :
    ∀ n, (Mldsa.Renyi.law μ k n).map (hmap f n) = Mldsa.Renyi.law μ k' n
  | 0 => Measure.map_id
  | n + 1 => by
    have ih := law_map μ hf k k' hk n
    have := Mldsa.Renyi.finite_law μ k n
    have := Mldsa.Renyi.finite_law μ k' n
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hH := measurable_hmap (A₀ := A₀) hf (n + 1)
    rw [lintegral_map hg hH]
    have hg' : Measurable fun z : Mldsa.Renyi.Hist A₀ (fun _ => Z) n × Z => g z := hg
    have hgH : Measurable fun z : Mldsa.Renyi.Hist A₀ (fun _ => X) n × X => g (hmap f (n + 1) z) :=
      hg.comp hH
    change ∫⁻ z, g (hmap f (n + 1) z) ∂(Mldsa.Renyi.law μ k n ⊗ₘ k n) =
      ∫⁻ z, g z ∂(Mldsa.Renyi.law μ k' n ⊗ₘ k' n)
    rw [Measure.lintegral_compProd hgH, Measure.lintegral_compProd hg']
    have inner : ∀ h, ∫⁻ x, g (hmap f (n + 1) (h, x)) ∂(k n h) =
        ∫⁻ y, g (hmap f n h, y) ∂(k' n (hmap f n h)) := fun h => by
      have hm : Measurable fun y : Z => g (hmap f n h, y) := hg'.comp measurable_prodMk_left
      rw [hk, lintegral_map hm hf]
      rfl
    have hF : Measurable fun h' : Mldsa.Renyi.Hist A₀ (fun _ => Z) n => ∫⁻ y, g (h', y) ∂(k' n h') :=
      hg'.lintegral_kernel_prod_right'
    have e := lintegral_map (μ := Mldsa.Renyi.law μ k n) hF (measurable_hmap (A₀ := A₀) hf n)
    rw [ih] at e
    exact (lintegral_congr inner).trans e.symm

end Hist

def toD (o : Obs ι) : ObsD Unit ι := (if o.1 then some () else none, o.2)

def ofD (o : ObsD Unit ι) : Obs ι := (o.1.isSome, o.2)

lemma measurable_toD : Measurable (toD (ι := ι)) :=
  ((measurable_from_top (f := fun b : Bool => if b then some () else none)).comp measurable_fst).prodMk
    measurable_snd

lemma measurable_ofD : Measurable (ofD (ι := ι)) :=
  ((measurable_from_top (f := fun o : Option Unit => o.isSome)).comp measurable_fst).prodMk
    measurable_snd

lemma ofD_toD : ofD ∘ toD = (id : Obs ι → Obs ι) := by
  funext o
  rcases o with ⟨_ | _, z⟩ <;> rfl

lemma stepD_ofActs (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (x : ι → ℝ) :
    stepD ρ (ActsD.ofActs A) j a x = (stepM ρ A j a x).map toD := by
  have hmask : Measurable (mask (Y.I j)) := by
    refine Measurable.of_eval fun i => ?_
    unfold mask
    by_cases h : i ∈ Y.I j
    · simp only [h, if_true]; exact measurable_pi_apply i
    · simp only [h, if_false]; exact measurable_const
  have hm : Measurable fun z : ι → ℝ =>
      ((true, mask (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z)) : Obs ι) :=
    measurable_const.prodMk (hmask.comp (by fun_prop))
  unfold stepD stepM
  rw [Measure.map_add _ _ measurable_toD, Measure.map_smul _ measurable_toD.aemeasurable, Measure.map_smul _ measurable_toD.aemeasurable,
    Measure.map_map measurable_toD hm, Measure.map_dirac' measurable_toD]
  simp only [Fintype.sum_unique]
  rfl

section Views

variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

lemma stepK_app {W M H : Type} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace M] [MeasurableSpace H] (m : W → Measure M) (c : H → W) (hc : Measurable c) (h : H) :
    stepK m c hc h = m (c h) := rfl

lemma respondD_ofActs (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (m : Move β J V) :
    respondD ρ (ActsD.ofActs A) x m = (respond ρ A x m).map toD := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp only [respondD, respond]
    rw [Measure.map_dirac' measurable_toD]
    rfl
  · simp only [respondD, respond]
    exact stepD_ofActs ρ A j a (x B)

lemma respond_eq_map (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (m : Move β J V) :
    respond ρ A x m = (respondD ρ (ActsD.ofActs A) x m).map ofD := by
  rw [respondD_ofActs, Measure.map_map measurable_ofD measurable_toD, ofD_toD, Measure.map_id]

lemma usedD_hmap (ch : ∀ t, Hs A₀ ι t → Move β J V) :
    ∀ t (h : HsD A₀ Unit ι t), usedD (fun t h => ch t (hmap ofD t h)) t h = used ch t (hmap ofD t h)
  | 0, _ => rfl
  | t + 1, h => by
    have ih := usedD_hmap ch t h.1
    change (match (ch t (hmap ofD t h.1) : Option (β × J × V)) with
        | none => usedD (fun t h => ch t (hmap ofD t h)) t h.1
        | some m => insert (m.1, m.2.1) (usedD (fun t h => ch t (hmap ofD t h)) t h.1)) =
      (match (ch t (hmap ofD t h.1) : Option (β × J × V)) with
        | none => used ch t (hmap ofD t h.1)
        | some m => insert (m.1, m.2.1) (used ch t (hmap ofD t h.1)))
    rw [ih]

end Views

end Moulin.Proof.Outcomes
