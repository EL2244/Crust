import GyreHelped.Engine.Proof.Carry.Step.RoundTools
/-! # A take's run counts

A holder takes a label only under a run that counts, and a run that counts keeps counting. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

section Takes
variable {Q : Type} {R : Q → Type} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
theorem procStep_takes (mv : Move p L) (n : PId) (s : State p L) :
    Leaves (fun y => y.2.takes = s.takes) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · split
      · exact leaves_map' fun _ => rfl
      · exact leaves_pure' rfl
    · exact leaves_pure' rfl
  · split
    · split
      · refine leaves_map' fun _ => ?_
        dsimp only
        split
        · split <;> rfl
        · split <;> rfl
        · rfl
      · split
        · refine leaves_pure' ?_
          split <;> rfl
        · exact leaves_pure' rfl
    · exact leaves_pure' rfl
/-- A move adds a take only for a run that counts. -/
theorem answer_takes (mv : Move p L) (s : State p L) :
    Leaves (fun y => ∀ t ∈ y.2.takes, t ∈ s.takes ∨ t.2.1.rid.run ∈ s.born)
      (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  have proc : ∀ mv n, Leaves (fun y => ∀ t ∈ y.2.takes, t ∈ s.takes ∨ t.2.1.rid.run ∈ s.born)
      (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := fun mv n =>
    leaves_mono (procStep_takes expandA sl plant ω mv n s) fun y e t ht => .inl (e ▸ ht)
  cases mv with
  | deal n nm => exact proc _ n
  | take n nm got => exact proc _ n
  | send n => exact proc _ n
  | shown n o => exact proc _ n
  | echo n => exact proc _ n
  | pass n => exact proc _ n
  | lists n Ls => exact proc _ n
  | sealed n Ls => exact proc _ n
  | toss n => exact proc _ n
  | accept i lab named =>
    simp only [answerWith]
    split
    · refine leaves_pure' ?_
      split
      · split
        · rename_i h
          intro t ht
          rcases List.mem_append.1 ht with ht | ht
          · exact .inl ht
          · rw [List.mem_singleton.1 ht]; exact .inr h.2.1
        · exact fun t ht => .inl ht
      · exact fun t ht => .inl ht
    · exact leaves_pure' fun t ht => .inl ht
  | _ =>
    simp only [answerWith]
    repeat' (first
      | exact leaves_pure' fun t ht => .inl ht
      | exact leaves_map' fun _ t ht => .inl ht
      | refine leaves_bind' _ fun _ => ?_
      | refine leaves_pure' ?_
      | exact fun t ht => .inl ht
      | split)
end Takes

section Reach
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
/-- In a reached state, each take's run counts. -/
theorem takes_born (h : Reached H expandA sl ω s) : ∀ t ∈ s.takes, t.2.1.rid.run ∈ s.born := by
  induction h with
  | refl => intro t ht; simp [State.empty] at ht
  | tail hr hn ih =>
    have e := Next.extends H expandA sl ω hn
    obtain ⟨mv, r, hp⟩ := hn
    intro t ht
    rcases Leaves.of_possible (answer_takes (Q := Empty) (R := fun _ => Unit) H expandA sl _ ω mv _) hp t ht with h | h
    · exact e.born.subset (ih t h)
    · exact e.born.subset h
end Reach
end GyreHelped.Engine.Rounds
