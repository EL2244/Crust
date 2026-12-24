import Rime.Proof.Lemmas.Sampler.Analysis1
import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def vC (num den : ℕ) (m : List ℕ) : ℝ :=
  (4 * ((num : ℝ) / den) - (Asum m 1 : ℝ)) / TT m ^ 2

def DHead : Prop := ∀ m : List ℕ, (dList m).getD 0 0 = one ∧ (dList m).getD 1 0 = 0 ∧ dR m 0 = 1 ∧ dR m 1 = 0

def DErr : Prop := ∀ m : List ℕ, (∀ r, 0 ≤ dR m r ∧ dR m r ≤ (dMax r : ℝ) * TT m ^ (2 * r)) →
  ∀ r ≤ 10, |(((dList m).getD r 0 : ℤ) : ℝ) - 2 ^ 256 * (dR m r / TT m ^ (2 * r))| ≤ 16

def HErr : Prop := ∀ (w : ℤ) (d : List ℤ) (g : ℕ) (v : ℝ) (dr : ℕ → ℝ), 123 ≤ v → v ≤ 496 →
  |(w : ℝ) - 2 ^ 256 / v| ≤ 1 → (g : ℝ) ≤ 1.09 * v →
  (∀ r ≤ 10, |((d.getD r 0 : ℤ) : ℝ) - 2 ^ 256 * dr r| ≤ 16) →
  (∀ r, 0 ≤ dr r ∧ dr r ≤ (dMax r : ℝ)) → dr 0 = 1 →
  |((sHerm w d g : ℤ) : ℝ) - 2 ^ 256 * ∑ r ∈ Finset.range 11, (-1) ^ r * dr r * psi v (g : ℝ) (2 * r)| ≤ 2 ^ 40

def PMap : Prop := ∀ (num den : ℕ) (m : List ℕ), 0 < den →
  pList num den m = (List.range 256).map fun g =>
    if inCut num den m.length g = true then
      mulF (Analysis.ea (qExp (wInv num den m)) (mulF (qExp (wInv num den m)) (qExp (wInv num den m))) g).1
        (sHerm (wInv num den m) (dList m) g) * (if g = 0 then 1 else 2)
    else 0

def WErr : Prop := ∀ (num den : ℕ) (m : List ℕ), 0 < den → 0 < vC num den m →
  |((wInv num den m : ℤ) : ℝ) - 2 ^ 256 / vC num den m| ≤ 1

def EErr : Prop := ∀ (w : ℤ) (v : ℝ), 123 ≤ v → v ≤ 496 → |(w : ℝ) - 2 ^ 256 / v| ≤ 1 → ∀ g : ℕ, g ≤ 255 →
  |(((Analysis.ea (qExp w) (mulF (qExp w) (qExp w)) g).1 : ℤ) : ℝ) - 2 ^ 256 * Real.exp (-(g : ℝ) ^ 2 / (2 * v))| ≤
    2 ^ 17 + 2 ^ 25 * Real.exp (-(g : ℝ) ^ 2 / (2 * v))

end Rime.Lemmas.Sampler.S.Fix
