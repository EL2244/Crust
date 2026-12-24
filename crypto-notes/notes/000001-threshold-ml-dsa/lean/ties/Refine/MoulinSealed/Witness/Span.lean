import Refine.MoulinSealed.Statement.Span
import Refine.MoulinSealed.Witness.Tests
/-! # Readings for whole runs exist -/
noncomputable section
namespace Refine.MoulinSealed
open Classical Common MoulinMajority MoulinMajority.Sealed

/-- The purpose follows the period, the list and the common code follow the hash, and the private code follows the sum. -/
def spanning : Whole three := ⟨tables, fun s => if s.1 = 0 then [2, 0] else [4, 0], reading.key, reading.number,
  fun v _ => if v = 0 then [] else [1], fun y _ _ => if y.isSome then [7] else [8], fun v => if v = 0 then [0, 1, 2] else [0, 1], reading.rest⟩
/-- Each reading is the local reading of some reading for whole runs. One of these, whose four fields vary, meets the premises of SpanApart among three parties, at
two draws under two purposes. -/
def Spans : Prop := (∀ (G : Setup) (R : Reading G), ∃ W : Whole G, ∀ s v y, W.on s v y = R) ∧
  let W := spanning; let S : List (Party three) := [0, 1, 2]
  Distinct { W.on 0 0 none with listed := S } ∧ (∀ s, (W.purpose s).length = 2) ∧ (∀ v, (W.listed v).length ≤ 256) ∧
  W.purpose (0, 0) ≠ W.purpose (1, 0) ∧ W.listed 0 ≠ W.listed 1 ∧ W.common 0 ≠ W.common 1 ∧ W.own none ≠ W.own (some 0) ∧
  ∀ p < 2, let x : Point three := .draw 0 (p, 0); Small { W.near x with listed := S } x ∧ (W.near x).input x ≠ none
theorem spans : Spans := by
  have one : (1 : Dig) ≠ 0 := fun e => by simpa using congrFun e 0
  refine ⟨fun _ R => ⟨⟨R.X, fun _ => R.purpose, R.key, R.number, fun _ => R.common, fun _ => R.own, fun _ => R.listed, R.rest⟩, fun _ _ _ => rfl⟩,
    ⟨by decide, rfl, by decide⟩, fun s => ?_, fun v => ?_, by decide, by simp [spanning, one], fun e => ?_, fun e => ?_,
    fun p h => ⟨h.trans (by norm_num), nofun⟩⟩
  · simp only [spanning]; split_ifs <;> rfl
  · simp only [spanning]; split_ifs <;> decide
  · simpa [spanning, one] using congrFun e {}
  · exact absurd (congrFun (congrFun e 0) 0) (by decide)
end Refine.MoulinSealed
