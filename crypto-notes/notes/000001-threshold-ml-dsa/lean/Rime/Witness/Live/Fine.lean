import Rime.Model.Functions
open Common
namespace Rime.Live
open Finset
set_option maxRecDepth 100000
def fineOut : Out := fun i => .ofNat _ (if i.val < 8 then 77 * i.val + 13 else (i.val * i.val * 37 + 11 * i.val) % 199)
def fineBall : Challenge := fun k =>
  if Nat.testBit 115791868381433098541387777071713922866063831120614917113494469518434326544512 k then
    (if Nat.testBit 97320365742707479166024682279603505802044210199795423556374520793547289919488 k then -1 else 1) else 0
theorem fine_ball : sampleInBall fineOut = fineBall := by
  have : ∀ k : Fin 256, sampleInBall fineOut k = fineBall k := by decide +kernel
  exact funext this
def timesL (a b : Fin 256 → ℤ) (k : Fin 256) : ℤ :=
  ((List.finRange 256).map fun e => (if e ≤ k then a (k - e) else -a (k - e)) * b e).sum
theorem times_eq : times = timesL := by
  funext a b k; rw [times, timesL, Fin.sum_univ_def]
theorem fine_weight : #{k | fineBall k ≠ 0} = 49 := by decide +kernel
theorem fine_energy : ((List.finRange 256).map fun m =>
    if 1 ≤ m.val ∧ m.val ≤ 127 then timesL fineBall (conj fineBall) m ^ 2 else 0).sum = 1067 := by decide +kernel
theorem fine_flat : ((List.finRange 256).map fun m => timesL (conj fineBall) (fun _ => 1) m ^ 2).sum = 12424 := by
  decide +kernel
theorem fine_small : ∀ k, |fineBall k| ≤ 1 := by decide +kernel
end Rime.Live
