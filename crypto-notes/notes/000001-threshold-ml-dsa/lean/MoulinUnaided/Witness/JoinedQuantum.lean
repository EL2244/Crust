import MoulinUnaided.Statement.JoinedQuantum
/-! # A witness and a control for the quantum form of the join -/
noncomputable section
namespace MoulinUnaided.Joined.Quantum.Witness
open Classical Common Common.Threshold Moulin _root_.Quantum
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

def junk : (x : Engine.Move (rest Q Z C R).face) → x.Reply
  | .base _ => none | .start .. => none | .reply .. => none | .audit _ => none | .coin .. => none | .pass .. => none | .look => []
abbrev one : Regs := { X := Unit, V := ZMod 2, W := Unit, K := 1 }
/-- One quantum call of `H`, then a fixed output. -/
def peek (f : Forgery τ) : Forger Q Z C R := ⟨one, fun z => if z.2.1 = 0 then 1 else 0, fun _ =>
  .layer {0} (fun _ => .ask (.base (.inl (.oracle (.hash [])))) fun _ => .ret 0) (.ret f)⟩
theorem shadow_peek (f i) : (peek (Q := Q) (Z := Z) (C := C) (R := R) f).shadow i = .ask (.base (.inl (.oracle (.hash [])))) fun _ => .ret f := rfl
theorem mass_one : mass (S := one) (fun z => if z.2.1 = 0 then 1 else 0) = 1 := by
  simp [mass, apply_ite (‖·‖ ^ 2 : ℂ → ℝ)]; decide
/-- **An adversary with one quantum call meets the counts.** -/
theorem counts_peek (f) : Counts (peek (Q := Q) (Z := Z) (C := C) (R := R) f) 1 1 0 0 :=
  ⟨⟨mass_one,
    fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩, fun i => by rw [shadow_peek]; exact ⟨le_rfl, fun _ => trivial⟩⟩
/-- A layer that notes whether it was called, as an extractor that records queries would. -/
def noting (s₀ : Start Q Z C R) : Layer (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) Unit Nothing Bool :=
  ⟨Bool, Empty, Nothing, fun _ => .pure (), fun _ => pure (s₀, false), fun x _ => pure (junk x, true), fun _ s => pure s⟩
/-- **Control.** A layer that records calls is no quantum program in the sense of `Runs`. -/
theorem not_runs (s₀ : Start Q Z C R) (f) : ¬ Runs (peek f) (noting s₀) 1 1 0 0 := fun u => by
  have := u.1 () Unit (fun x => x.elim) ()
  change PMF.pure (true, ()) = PMF.pure (false, ()) at this
  have e := congrArg (fun p : PMF (Bool × Unit) => p (true, ())) this
  simp [PMF.pure_apply] at e
end MoulinUnaided.Joined.Quantum.Witness
