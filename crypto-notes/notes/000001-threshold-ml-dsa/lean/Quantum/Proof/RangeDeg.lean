import Quantum.Proof.RangePlan
import Common.Prog
import Common.Oracle
/-! # Functions of few cells: sums, products, real parts and one cell

Deg D f says that f is a sum of functions that each read at most D cells of a table. These lemmas let a proof count
the cells that a chance reads. -/
noncomputable section
namespace Quantum.Range
open Classical

variable {C : Type} {V : C → Type}

/-- The functions that read at most D cells. -/
def Juntas (𝕜 : Type) (D : ℕ) : Set (((c : C) → V c) → 𝕜) :=
  {g | ∃ T : Finset C, T.card ≤ D ∧ ∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u'}

section field
variable {𝕜 : Type} [Field 𝕜]

theorem deg_iff {D : ℕ} {f : ((c : C) → V c) → 𝕜} : Deg D f ↔ f ∈ Submodule.span 𝕜 (Juntas (V := V) 𝕜 D) := Iff.rfl

omit [Field 𝕜] in
theorem juntas_mono {D D' : ℕ} (h : D ≤ D') : Juntas (V := V) 𝕜 D ⊆ Juntas 𝕜 D' :=
  fun _ ⟨T, hT, hg⟩ => ⟨T, hT.trans h, hg⟩

theorem Deg.mono {D D' : ℕ} {f : ((c : C) → V c) → 𝕜} (h : D ≤ D') (hf : Deg D f) : Deg D' f :=
  Submodule.span_mono (juntas_mono h) hf

theorem Deg.of_junta {D : ℕ} {f : ((c : C) → V c) → 𝕜} (T : Finset C) (hT : T.card ≤ D)
    (hf : ∀ u u', (∀ c ∈ T, u c = u' c) → f u = f u') : Deg D f :=
  Submodule.subset_span ⟨T, hT, hf⟩

theorem Deg.const (D : ℕ) (a : 𝕜) : Deg (V := V) D fun _ => a :=
  Deg.of_junta ∅ (by simp) fun _ _ _ => rfl

theorem Deg.zero (D : ℕ) : Deg (V := V) (𝕜 := 𝕜) D fun _ => 0 := Deg.const D 0

theorem Deg.add {D : ℕ} {f g : ((c : C) → V c) → 𝕜} (hf : Deg D f) (hg : Deg D g) : Deg D fun u => f u + g u :=
  Submodule.add_mem _ hf hg

theorem Deg.smul {D : ℕ} {f : ((c : C) → V c) → 𝕜} (a : 𝕜) (hf : Deg D f) : Deg D fun u => a * f u :=
  Submodule.smul_mem _ a hf

theorem Deg.neg {D : ℕ} {f : ((c : C) → V c) → 𝕜} (hf : Deg D f) : Deg D fun u => -f u := by
  simpa using hf.smul (-1)

theorem Deg.sub {D : ℕ} {f g : ((c : C) → V c) → 𝕜} (hf : Deg D f) (hg : Deg D g) : Deg D fun u => f u - g u := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Deg.sum {ι : Type} (s : Finset ι) {D : ℕ} {f : ι → ((c : C) → V c) → 𝕜} (hf : ∀ i ∈ s, Deg D (f i)) :
    Deg D fun u => ∑ i ∈ s, f i u := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.zero (V := V) (𝕜 := 𝕜) D
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A product of a function of a cells and a function of b cells reads a + b cells. -/
theorem junta_mul {a b : ℕ} {f g : ((c : C) → V c) → 𝕜} (hf : f ∈ Juntas (V := V) 𝕜 a) (hg : g ∈ Juntas (V := V) 𝕜 b) :
    (fun u => f u * g u) ∈ Juntas (V := V) 𝕜 (a + b) := by
  obtain ⟨T, hT, hf⟩ := hf
  obtain ⟨T', hT', hg⟩ := hg
  refine ⟨T ∪ T', (Finset.card_union_le _ _).trans (Nat.add_le_add hT hT'), fun u u' h => ?_⟩
  dsimp only
  rw [hf u u' fun c hc => h c (Finset.mem_union_left _ hc), hg u u' fun c hc => h c (Finset.mem_union_right _ hc)]

theorem Deg.mul {a b : ℕ} {f g : ((c : C) → V c) → 𝕜} (hf : Deg a f) (hg : Deg b g) : Deg (a + b) fun u => f u * g u := by
  induction hf using Submodule.span_induction with
  | mem f' hf' =>
    induction hg using Submodule.span_induction with
    | mem g' hg' => exact Submodule.subset_span (junta_mul hf' hg')
    | zero => simpa using Deg.zero (V := V) (𝕜 := 𝕜) (a + b)
    | add g₁ g₂ _ _ h₁ h₂ => simpa [mul_add] using h₁.add h₂
    | smul c g' _ h => simpa [mul_left_comm] using h.smul c
  | zero => simpa using Deg.zero (V := V) (𝕜 := 𝕜) (a + b)
  | add f₁ f₂ _ _ h₁ h₂ => simpa [add_mul] using h₁.add h₂
  | smul c f' _ h => simpa [mul_assoc] using h.smul c

theorem Deg.prod {ι : Type} (s : Finset ι) {D : ι → ℕ} {f : ι → ((c : C) → V c) → 𝕜} (hf : ∀ i ∈ s, Deg (D i) (f i)) :
    Deg (∑ i ∈ s, D i) fun u => ∏ i ∈ s, f i u := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (V := V) 0 (1 : 𝕜)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A function of one cell. -/
theorem Deg.cell (c : C) (φ : V c → 𝕜) : Deg (V := V) 1 fun u => φ (u c) :=
  Deg.of_junta {c} (by simp) fun u u' h => by rw [h c (Finset.mem_singleton_self c)]

/-- A function of what a map reads from one cell. -/
theorem Deg.of_cell {β : Type} (c : C) (G : ((c : C) → V c) → β) (hG : ∀ u u', u c = u' c → G u = G u') (φ : β → 𝕜) :
    Deg (V := V) 1 fun u => φ (G u) :=
  Deg.of_junta {c} (by simp) fun u u' h => by rw [hG u u' (h c (Finset.mem_singleton_self c))]
end field

/-! ## Complex and real values -/
theorem junta_re {D : ℕ} {f : ((c : C) → V c) → ℂ} (hf : f ∈ Juntas (V := V) ℂ D) :
    (fun u => (f u).re) ∈ Juntas (V := V) ℝ D ∧ (fun u => (f u).im) ∈ Juntas (V := V) ℝ D := by
  obtain ⟨T, hT, hf⟩ := hf
  exact ⟨⟨T, hT, fun u u' h => congrArg Complex.re (hf u u' h)⟩, ⟨T, hT, fun u u' h => congrArg Complex.im (hf u u' h)⟩⟩

theorem Deg.re_im {D : ℕ} {f : ((c : C) → V c) → ℂ} (hf : Deg D f) :
    Deg D (fun u => (f u).re) ∧ Deg D fun u => (f u).im := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact ⟨Submodule.subset_span (junta_re hg).1, Submodule.subset_span (junta_re hg).2⟩
  | zero => exact ⟨by simpa using Deg.zero (V := V) (𝕜 := ℝ) D, by simpa using Deg.zero (V := V) (𝕜 := ℝ) D⟩
  | add g₁ g₂ _ _ h₁ h₂ => exact ⟨by simpa using h₁.1.add h₂.1, by simpa using h₁.2.add h₂.2⟩
  | smul a g _ h =>
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using (h.1.smul a.re).add (h.2.smul (-a.im))
    · simpa using (h.2.smul a.re).add (h.1.smul a.im)

theorem Deg.re {D : ℕ} {f : ((c : C) → V c) → ℂ} (hf : Deg D f) : Deg D fun u => (f u).re := hf.re_im.1

theorem Deg.ofReal {D : ℕ} {f : ((c : C) → V c) → ℝ} (hf : Deg D f) : Deg D fun u => (f u : ℂ) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    exact Deg.of_junta T hT fun u u' h => by rw [hg u u' h]
  | zero => simpa using Deg.zero (V := V) (𝕜 := ℂ) D
  | add g₁ g₂ _ _ h₁ h₂ => simpa using h₁.add h₂
  | smul a g _ h => simpa using h.smul (a : ℂ)

theorem Deg.conj {D : ℕ} {f : ((c : C) → V c) → ℂ} (hf : Deg D f) : Deg D fun u => (starRingEnd ℂ) (f u) := by
  have h : (fun u => (starRingEnd ℂ) (f u)) = fun u => ((f u).re : ℂ) + (-(f u).im : ℝ) * Complex.I := by
    funext u; apply Complex.ext <;> simp
  rw [h]
  exact hf.re.ofReal.add (by simpa [mul_comm] using (hf.re_im.2.neg.ofReal).mul (Deg.const (V := V) 0 Complex.I))

/-- The squared norm of a function of a cells reads 2 a cells. -/
theorem Deg.normSq {a : ℕ} {f : ((c : C) → V c) → ℂ} (hf : Deg a f) : Deg (a + a) fun u => ‖f u‖ ^ 2 := by
  have h : (fun u => ‖f u‖ ^ 2) = fun u => (f u * (starRingEnd ℂ) (f u)).re := by
    funext u; rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [h]
  exact (hf.mul hf.conj).re

/-- A table read through a map whose cells each read one cell keeps the degree. -/
theorem Deg.comp {𝕜 C' : Type} [Field 𝕜] {V' : C' → Type} {D : ℕ} {f : ((c : C) → V c) → 𝕜} (hf : Deg D f)
    (m : ((c : C') → V' c) → (c : C) → V c) (hm : ∀ c, ∃ c', ∀ u u', u c' = u' c' → m u c = m u' c) :
    Deg D fun u => f (m u) := by
  choose e he using hm
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    exact Deg.of_junta (T.image e) (Finset.card_image_le.trans hT) fun u u' h =>
      hg _ _ fun c hc => he c u u' (h _ (Finset.mem_image_of_mem e hc))
  | zero => simpa using Deg.zero (V := V') (𝕜 := 𝕜) D
  | add g₁ g₂ _ _ h₁ h₂ => simpa using h₁.add h₂
  | smul a g _ h => simpa using h.smul a

/-! ## Routines -/
open Common
variable {Q β : Type} {R : Q → Type}
/-- The value of a routine with no draw on the fixed answers g. A draw gives 0. -/
def eval [Zero β] (g : (x : Q) → R x) : Prog Q R β → β
  | .ret b => b
  | .draw .. => 0
  | .ask x k => eval g (k (g x))

/-- A function of the value of a routine with at most J calls reads J cells. -/
theorem Deg.routine {𝕜 : Type} [Field 𝕜] [Zero β] [∀ x, Finite (R x)] {F : Finset Q} {a : Q → Bool}
    (g : ((c : C) → V c) → (x : Q) → R x) (hg : ∀ x ∈ F, ∃ c, ∀ u u', u c = u' c → g u x = g u' x) (φ : β → 𝕜)
    (f : Prog Q R β) (J : ℕ) (hW : Within (fun _ => Set.univ) F f) (hf : Law.Plain a f J) :
    Deg J fun u => φ (eval (g u) f) := by
  induction f generalizing J with
  | ret b => exact Deg.const J (φ b)
  | draw p k _ => exact hf.elim
  | ask x k ih =>
    obtain ⟨_, hJ, hk⟩ := hf
    obtain ⟨c, hc⟩ := hg x hW.1
    have := Fintype.ofFinite (R x)
    have e : (fun u => φ (eval (g u) (.ask x k))) =
        fun u => ∑ r : R x, (if g u x = r then 1 else 0) * φ (eval (g u) (k r)) := by
      funext u; simp [eval]
    rw [e]
    refine Deg.sum (𝕜 := 𝕜) _ fun r _ => Deg.mono (𝕜 := 𝕜) (show 1 + (J - 1) ≤ J by omega) ?_
    exact (Deg.of_cell c (fun u => g u x) hc fun y => if y = r then (1 : 𝕜) else 0).mul
      (ih r (J - 1) (hW.2 r trivial) (hk r))
end Quantum.Range
