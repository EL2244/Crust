import Moulin.Model.Renyi.Adaptive

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Outcomes
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

scoped instance instMeasurableSpaceOption (D : Type) : MeasurableSpace (Option D) := ⊤
scoped instance instMeasurableSingletonClassOption (D : Type) : MeasurableSingletonClass (Option D) :=
  ⟨fun _ => trivial⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V D : Type}

structure ActsD (Y : Layout ι J) (V D : Type) where
  v : J → V → ι → ℝ
  supp : ∀ j a i, i ∉ Y.I j → v j a i = 0
  g : J → V → D → ℝ
  p : J → V → D → (ι → ℝ) → ℝ

variable {Y : Layout ι J}

namespace ActsD

variable [Fintype D] (A : ActsD Y V D)

def one : Acts Y V := ⟨A.v, A.supp, fun j a => ∑ d, A.g j a d, fun j a x => ∑ d, A.p j a d x⟩

def sim : ActsD Y V D := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, A.g, fun j a d _ => A.g j a d⟩

end ActsD

abbrev ObsD (D ι : Type) := Option D × (ι → ℝ)

noncomputable def stepD [Fintype D] (ρ : ℝ) (A : ActsD Y V D) (j : J) (a : V) (x : ι → ℝ) :
    Measure (ObsD D ι) :=
  (∑ d, ENNReal.ofReal (A.p j a d x) •
      (γ ι).map (fun z => ((some d, mask (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z)) : ObsD D ι))) +
    ENNReal.ofReal (1 - ∑ d, A.p j a d x) • Measure.dirac (none, 0)

variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

abbrev HsD (A₀ D ι : Type) (t : ℕ) := Shared.Mldsa.Renyi.Hist A₀ (fun _ => ObsD D ι) t

def usedD (ch : ∀ t, HsD A₀ D ι t → Move β J V) : ∀ t, HsD A₀ D ι t → Finset (β × J)
  | 0, _ => ∅
  | t + 1, h => match (ch t h.1 : Option (β × J × V)) with
    | none => usedD ch t h.1
    | some m => insert (m.1, m.2.1) (usedD ch t h.1)

def LegalD (ch : ∀ t, HsD A₀ D ι t → Move β J V) : Prop :=
  ∀ t h B j a, ch t h = (some (B, j, a) : Option (β × J × V)) → (B, j) ∉ usedD ch t h

noncomputable def respondD [Fintype D] (ρ : ℝ) (A : ActsD Y V D) (x : β → ι → ℝ) (m : Move β J V) :
    Measure (ObsD D ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (none, 0)
  | some m => stepD ρ A m.2.1 m.2.2 (x m.1)

structure GateD [Fintype D] (ρ bb Smax cap gb cb ρ0 : ℝ) (A : ActsD Y V D) : Prop where
  v_le : ∀ j a, Renyi.sq (A.v j a) ≤ bb ^ 2 * ρ ^ 2
  g_nonneg : ∀ j a d, 0 ≤ A.g j a d
  g_pos : ∀ j a, 0 < ∑ d, A.g j a d
  g_le : ∀ j a, ∑ d, A.g j a d ≤ gb
  c_le : ∀ j a, (∑ d, A.g j a d) * Real.exp Smax ≤ cb
  nonneg : ∀ j a d x, 0 ≤ A.p j a d x
  le_one : ∀ j a x, ∑ d, A.p j a d x ≤ 1
  shut : ∀ j a d x, A.g j a d = 0 → A.p j a d x = 0
  window : ∀ j a d x, |A.one.S ρ j a x| ≤ cap → A.one.S ρ j a x ≤ Smax →
    |A.p j a d x - A.g j a d * Real.exp (A.one.S ρ j a x)| ≤
      ρ0 * (A.g j a d * Real.exp (A.one.S ρ j a x))
  above_le : ∀ j a d x, |A.one.S ρ j a x| ≤ cap → Smax < A.one.S ρ j a x →
    A.p j a d x ≤ A.g j a d * Real.exp (A.one.S ρ j a x) * (1 + ρ0)
  above_ge : ∀ j a x, |A.one.S ρ j a x| ≤ cap → Smax < A.one.S ρ j a x →
    (∑ d, A.g j a d) * Real.exp (A.one.S ρ j a x) -
        gb * (Real.exp (A.one.S ρ j a x) - Real.exp Smax) -
        ρ0 * ((∑ d, A.g j a d) * Real.exp Smax) ≤ ∑ d, A.p j a d x

end Moulin.Proof.Outcomes
