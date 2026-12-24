import RobustTables.Proof.CountsEvents

/-! # The bound on events is met

One honest party with two stays stands in the queue, and one faulty party misses two deadlines. It leaves the queue after the first, since it has fewer stays. So
`s f = 2` events occur at `s = 2` and `f = 1`, which is more than `f`. -/
noncomputable section
namespace RobustTables.Witness
open Common Finset Function Classical

/-- The honest party `false` waits in the queue with two stays. -/
def waiting : Line Bool := ⟨∅, [false], fun i => if i then 0 else 2⟩
/-- The faulty party `true` misses two deadlines. -/
def twice : List (Fault Bool) := [.late true, .late true]

/-- All premises of the bound hold at `s = 2` and `f = 1`, and two events occur. -/
theorem events_met : #({true} : Finset Bool) ≤ 1 ∧ waiting.named ⊆ {true} ∧ waiting.queue.Nodup ∧ (∀ i ∈ waiting.queue, i ∉ waiting.named) ∧
    #waiting.named + waiting.queue.length ≤ 1 ∧ (∀ x ∈ twice, x.party ∈ ({true} : Finset Bool)) ∧
    (∀ i ∉ ({true} : Finset Bool), waiting.stays i ≤ 2) ∧ waiting.events 1 twice = 2 * 1 := by
  refine ⟨by simp, by simp [waiting], by simp [waiting], by simp [waiting], by simp [waiting], by simp [twice, Fault.party], ?_, ?_⟩
  · intro i _
    cases i <;> simp [waiting]
  · simp [waiting, twice, Line.events, Line.step, Line.trim, Fault.party, update]

/-- With the faulty party alone in play and an empty queue, the same faults give one event. -/
theorem events_once : (⟨∅, [], fun _ => 0⟩ : Line Bool).events 1 twice = 1 := by
  simp [twice, Line.events, Line.step, Line.trim, Fault.party]

end RobustTables.Witness
