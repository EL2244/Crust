import Rime.Proof.Lemmas.Gaussian.RsdEnDefs
import Rime.Proof.Lemmas.Hybrids.CDefs
open Common.Smoothing Rime.Lemmas.Hybrids

open Finset

set_option maxRecDepth 20000

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)

theorem energy_eq (c : Fin 256 → ℤ) : C.energy c = (EnZ c : ℝ) := by
  unfold C.energy EnZ
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  unfold rmul C.conj acZ
  simp only [Matrix.mulVec, dotProduct, nega, C.cR]
  push_cast
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, neg_neg, sub_neg_eq_add, eps]
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    rw [if_neg hk']
    have hv : (k.val ≠ 0) := fun h => hk (Fin.ext h)
    have e : ((-k : Fin 256) : ℕ) = (256 - k.val) % 256 := Fin.val_neg' k
    have hm := m.isLt
    have hkl := k.isLt
    have h1' : (-k ≤ m) ↔ ¬ (m.val + k.val < 256) := by rw [Fin.le_def, e]; omega
    simp only [h1']
    by_cases h2 : m.val + k.val < 256 <;> simp [h2]

end Rime.Lemmas.Energy
