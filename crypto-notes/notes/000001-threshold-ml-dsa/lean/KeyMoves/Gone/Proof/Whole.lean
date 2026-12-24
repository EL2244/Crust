import KeyMoves.Gone.Statement
import KeyMoves.Proof.Kept

/-! # An erased place stays blank -/
namespace KeyMoves
open Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {s s' : State T} {x : Act T}

/-- An erased place has a list and a genesis. -/
def Local.Left (y : Local T) : Prop := y.gone = true → y.Blank ∧ y.seat ≠ none ∧ y.gen ≠ none
theorem left_put (h : ∀ q, (s.place q).Left) {p y} (e : y.Left) (q) : ((s.put p y).place q).Left := by
  rw [State.put_place]; split; exacts [e, h q]
theorem live {b : Bool} (e : b = false) (g : b = true) : False := by rw [e] at g; cases g
theorem Did.left (d : Did D C k s x s') (h : ∀ q, (s.place q).Left) (q) : (s'.place q).Left := by
  cases d <;> first | exact h q | refine left_put h (fun g => ?_) q
  case enter p _ _ _ free _ _ _ => exact ((h p g).2.1 free).elim
  case genesisFirst p _ _ _ _ _ gen _ _ _ => exact ((h p g).2.2 gen).elim
  case genesisLater p _ _ _ gen _ _ _ _ => exact ((h p g).2.2 gen).elim
  case see p n _ _ => exact ⟨by have := (h p g).1; rw [Local.Blank] at this ⊢; rw [this], (h p g).2⟩
  case restart p => exact ⟨by have := (h p g).1; rw [Local.Blank] at this ⊢; rw [this], (h p g).2⟩
  case lose p R =>
    refine ⟨?_, (h p g).2⟩
    have := (h p g).1; rw [Local.Blank] at this ⊢; rw [this]; simp
  case erase member _ _ _ _ => exact ⟨rfl, by simp [member.seat], by simp [member.gen]⟩
  all_goals first
    | exact (live (State.Sits.gone (by assumption)) g).elim
    | exact (live (State.Member.toSits (by assumption)).gone g).elim
    | exact (live (State.Live.sits (by assumption)).choose_spec.choose_spec.gone g).elim
    | exact (live (State.Admits.sits (by assumption)).choose_spec.gone g).elim
theorem goesWhole : GoesWhole := fun _ _ _ => always_of_trace fun st _ h p g => by
  have : ∀ q, (st.place q).Left := h.onState (fun _ => nofun) (fun _ _ _ _ _ _ ih c => c.did.left ih) List.mem_cons_self
  exact (this p g).1

end KeyMoves
