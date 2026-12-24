import Block.Plain.Quantum.Statement
/-! # A witness and a control for the quantum form of the join -/
noncomputable section
namespace Block.Plain.Quantum.Witness
open Classical Common Common.Threshold Moulin _root_.Quantum Block.Joined
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

def junk : (x : Play Q Z C R) → x.Reply
  | .base _ => none | .start .. => none | .reply .. => none | .audit _ => none | .coin .. => none | .pass .. => none | .look => []
abbrev one : Regs := { X := Unit, V := ZMod 2, W := Unit, K := 1 }
/-- One quantum call of `H`, then a fixed output. -/
def peek (f : Forgery τ) : Forger Q Z C R := ⟨one, fun z => if z.2.1 = 0 then 1 else 0, fun _ =>
  .layer {0} (fun _ => .ask (.base (.inl (.oracle (.hash [])))) fun _ => .ret 0) (.ret f)⟩
/-- A layer that notes whether it was called, as an extractor that records queries would. -/
def noting (s₀ : Start Q Z C R) : Layer (Start Q Z C R) (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) Unit Nothing Bool :=
  ⟨Bool, Empty, Nothing, fun _ => .pure (), fun _ => pure (s₀, false), fun x _ => pure (junk x, true), fun _ s => pure s⟩
omit [Params] in
/-- **An adversary with one quantum call meets the counts.** Control: a layer that records calls is no quantum program in the sense of `Runs`. -/
def Peeks : Prop := ∀ [Params] Q Z C R f, Counts (peek f : Forger Q Z C R) 1 1 0 0 ∧ ∀ s₀, ¬ Runs (peek f : Forger Q Z C R) (noting s₀) 1 1 0 0
omit [Params] in
theorem mass_one : mass (S := one) (fun z => if z.2.1 = 0 then 1 else 0) = 1 := by
  simp [mass, apply_ite (‖·‖ ^ 2 : ℂ → ℝ)]; decide
omit [Params] in
theorem peeks : Peeks := fun Q Z C R f => by
  refine ⟨⟨⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
    fun i => ⟨le_rfl, fun _ => trivial⟩⟩, fun s₀ u => ?_⟩
  have := u.1 () Unit (fun x => x.elim) ()
  change PMF.pure (true, ()) = PMF.pure (false, ()) at this
  have e := congrArg (fun p : PMF (Bool × Unit) => p (true, ())) this
  simp [PMF.pure_apply] at e
end Block.Plain.Quantum.Witness
