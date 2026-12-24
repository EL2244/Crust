import Moulin.Statement.Verdict
import Moulin.Witness.Test
/-! # An environment of the verdict theorem -/
noncomputable section
namespace Moulin.Witness
open Common Rejection MeasureTheory Finset

/-- Uses attempt 0 of the one block at the first step, on the opened value v and the challenge of `Witness/Test`, and is idle after it. -/
def picks (v : Fp) : Environment Unit (Fp × Challenge) 1 1 where
  coins := Measure.dirac ()
  prob := inferInstance
  σ t _ := if t = 0 then some (0, 0, v, challenge) else none
  measurable _ _ := MeasurableSet.const _
  once t h i j a e := by
    obtain rfl : t = 0 := by by_contra n; simp [n] at e
    exact notMem_empty _
/-- The premises of Verdict.Hides hold for a key that passes and an environment that uses one attempt on a filtered challenge. -/
def Picks : Prop := KeyTest key ∧ ∀ v h, #(used (picks v).σ 1 h) = 1
theorem picks_one : Picks := ⟨key_passes, fun _ _ => rfl⟩
end Moulin.Witness
