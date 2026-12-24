import Rime.Proof.Lemmas.Sampler.Stmt

namespace Rime.Lemmas.Sampler.WAll
open Rime.Lemmas.Sampler

def QPos : Prop := ∀ w : ℤ, 0 ≤ w → w ≤ 4 * one → 0 ≤ qExp w

def PGood : Prop := ∀ (num den : ℕ) (m : List ℕ),
  0 ≤ qExp (wInv num den m) →
  (∀ g < 256, inCut num den m.length g = true → 0 < sHerm (wInv num den m) (dList m) g) →
  WeightsOK (weightsOf num den m)

def WRange : Prop := ∀ num den : ℕ, 0 < den → den ≤ 4 * num → num ≤ 496 * 4 ^ 12 * den →
  0 ≤ wInv num den (ladder num den) ∧ wInv num den (ladder num den) ≤ 4 * one

def SPos : Prop := ∀ num den : ℕ, 0 < den → den ≤ 4 * num → num ≤ 496 * 4 ^ 12 * den →
  ∀ g < 256, inCut num den (ladder num den).length g = true →
    0 < sHerm (wInv num den (ladder num den)) (dList (ladder num den)) g

end Rime.Lemmas.Sampler.WAll
