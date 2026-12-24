import Graupel.Proof.Rejection.AdDefs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V Λ : Type} [Fintype Λ] {Ξ : Type} [Fintype Ξ]

variable {Y : Layout ι J}

variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

def Concl [Countable V] (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀)
    [IsProbabilityMeasure μ] (ch : ∀ t, Past A₀ Λ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)),
    Legal ch → ∀ (T M : ℕ), (∀ h, (used ch T h).card ≤ M) →
      ∀ E : Set (Past A₀ Λ ι T), MeasurableSet E →
      process S ρ A μ ch hch T E ≤
        ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
            process S ρ A.simulated μ ch hch T E ^ (((a : ℝ) - 1) / a) +
          (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps

def _root_.Graupel.Rejection.Abstract.Tests.act (A : Tests Y V Λ Ξ) : Acts Y (V × Λ) :=
  ⟨fun j b => A.v j b.1, fun j b => A.supp j b.1, fun j b => A.g j b.1 b.2,
    fun j b _ => A.g j b.1 b.2⟩

noncomputable def EstepL (A : Tests Y V Λ Ξ) (f : St ι J (V × Λ) → ℝ) (s : St ι J (V × Λ)) (j : J)
    (a : V) : ℝ := ∑ l, A.P0 j a l * Estep A.act f s j (a, l)

structure SupG (A : Tests Y V Λ Ξ) (σ : ℝ) (f : St ι J (V × Λ) → ℝ) : Prop where
  meas : ∀ d, Measurable fun y => f (d, y)
  int : ∀ s j b, s.1 j = none → Integrable (fun z => f (accU Y s j b z)) (gaussian ι)
  le : ∀ s j a, s.1 j = none → EstepL A f s j a ≤ σ * f s

abbrev Sup (A : Tests Y V Λ Ξ) (f : St ι J (V × Λ) → ℝ) : Prop := SupG A 1 f

def Pot (A : Tests Y V Λ Ξ) (f : St ι J (V × Λ) → ℝ) (c : ℝ) : Prop :=
  ∃ Λ', Sup A Λ' ∧ (∀ s, 0 ≤ Λ' s) ∧ (∀ s, f s ≤ Λ' s) ∧ Λ' (init ι J (V × Λ)) ≤ c

noncomputable def lik (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (s : St ι J (V × Λ)) (ξ : Ξ) : ℝ :=
  ∏ j, match s.1 j with
    | none => 1
    | some (b, true) => al j b ξ / A.g j b.1 b.2 * nI ρ A.act j b s.2 (S.x ξ)
    | some (b, false) => be j b ξ / (1 - A.g j b.1 b.2)

noncomputable def Dens (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (al be : J → V × Λ → Ξ → ℝ)
    (s : St ι J (V × Λ)) : ℝ := ∑ ξ, S.w ξ * lik S ρ A al be s ξ

noncomputable def Rp (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) : St ι J (V × Λ) → ℝ :=
  Dens S ρ A (fun j b ξ => A.pa j b.1 b.2 ξ / A.P0 j b.1 b.2)
    fun j b ξ => A.pr j b.1 b.2 ξ / A.P0 j b.1 b.2

def BlockPot (S : Source Ξ ι) (ρ : ℝ) (A : Tests Y V Λ Ξ) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∃ R' Ψ : St ι J (V × Λ) → ℝ, (∀ d, Measurable fun y => R' (d, y)) ∧ (∀ s, 0 ≤ R' s) ∧
    (∀ s, R' s ≤ Rp S ρ A s) ∧ (∀ s, R' s ^ a / Rp S ρ A.simulated s ^ (a - 1) ≤ Ψ s) ∧
    SupG A σ Ψ ∧ Ψ (init ι J (V × Λ)) ≤ s0 ∧ Pot A (fun s => Rp S ρ A s - R' s) eps

section Ylevel
variable {U : Type}

noncomputable def WD (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) (y : ι → ℝ) : ℝ :=
  ∏ j, match d j with
    | some (a, false) => W j a y
    | _ => 1
noncomputable def TP (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U)
    (G : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ := mg (RejC Y d) fun z => WD W d z * G (z - uD ρ B d)
noncomputable def PP (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (G : (ι → ℝ) → ℝ)
    (s : St ι J U) : ℝ := mg (Unt Y s.1) (TP ρ B W s.1 G) s.2
noncomputable def NP (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (q : ℕ) (G : (ι → ℝ) → ℝ)
    (s : St ι J U) : ℝ := mg (Unt Y s.1) (fun z => TP ρ B W s.1 G z ^ (2 * q)) s.2
noncomputable def EWd (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) : ℝ := ∫ z, WD W d z ∂(gaussian ι)

structure Fam (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  g_pos : ∀ j b, 0 < B.g j b
  g_lt : ∀ j b, B.g j b < 1
  tame : ∀ j b, Tame (W j b)
  dep : ∀ j b, Reads (Y.I j) (W j b)

noncomputable def W0 (ρ : ℝ) (B : Acts Y U) (j : J) (b : U) (y : ι → ℝ) : ℝ :=
  (1 - B.g j b * wl (B.vt ρ j b) y) / (1 - B.g j b)

noncomputable def bW (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (j : J) (b : U) :
    (ι → ℝ) → ℝ := smooth ρ fun y => (1 - B.g j b) * W j b y

end Ylevel

noncomputable def WT (ρ Smax gb : ℝ) (A : Tests Y V Λ Ξ) (zt : J → V → Λ → (ι → ℝ) → ℝ) (j : J)
    (b : V × Λ) (y : ι → ℝ) : ℝ :=
  W1 ρ Smax gb A.act j b y + zt j b.1 b.2 y / (1 - A.g j b.1 b.2)

end Mldsa.LawG.Lb
