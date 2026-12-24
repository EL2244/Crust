import Graupel.Keygen.Program.Statement.QuantumWire
import Graupel.Keygen.Program.Witness.Quantum
import Common.Tools.Calls
/-! # A witness and a control for the quantum form of Game 3 on real messages -/
noncomputable section
namespace Graupel.Keygen.Program.QuantumWire.Witness
open Classical Common _root_.Quantum MoulinUnaided.EngineWire
open Graupel.Keygen.Program.Quantum.Witness (later one superposed mass_superposed)
variable {T N R : ℕ} {C : Finset Party} {Γ : Suite (setup T N C R)}

/-- One quantum call on both inputs, one classical call of G, one other call of the later protocol, and a fixed output. -/
def peek : Caller (rest (later false) T N C R).face Γ (ZMod 2) := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.inl (.base (.inl (some z)))) fun r => .ret (r.getD 0))
    (.ask (.inl (.G (.crs 0))) fun _ => .ask (.inl (.base (.inl none))) fun _ => .ret 0)⟩
/-- One call of G in a layer. -/
def asksG : Caller (rest (later false) T N C R).face Γ (ZMod 2) := ⟨one, superposed, fun _ =>
  .layer {0} (fun _ => .ask (.inl (.G (.crs 0))) fun _ => .ret 0) (.ret 0)⟩
/-- **The premises on the adversary can be met with one quantum call**, under any PRF and hash. A call of G in a layer keeps no caps. -/
def Met : Prop := ∀ T N C R (Γ : Suite (setup T N C R)),
  (Counts Option.isSome (peek (Γ := Γ)) 1 1 0 1 ∧ Asks (peek (Γ := Γ)).shadow 0 1 ∧ ∀ d h, ¬ (peek (Γ := Γ)).Caps (mark Option.isSome) 1 0 d h) ∧
  ∀ q d h, ¬ (asksG (Γ := Γ)).Caps (mark Option.isSome) 1 q d h
theorem calls_peek {c : Move (rest (later false) T N C R).face Γ ⊕ Small Γ → Bool} (h : ∀ z, c (.inl (.base (.inl (some z)))) = false)
    {k} (l : (c (.inl (.G (.crs 0)))).toNat + (c (.inl (.base (.inl none)))).toNat ≤ k) (i) : ((peek (Γ := Γ)).shadow i).Calls c k :=
  Prog.Calls.bind_le (a := 0) (Prog.Calls.map (Prog.Calls.mono (Prog.Calls.each (a := 0) fun _ => by
    exact ⟨(congrArg Bool.toNat (h _)).le, fun _ => trivial⟩) (Nat.mul_zero _).le)) (fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩)
    (Nat.zero_add k).le
theorem met : Met := fun _ _ _ _ _ =>
  ⟨⟨⟨⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      fun i => (calls_peek (fun _ => rfl) le_rfl i).law⟩,
    ⟨calls_peek (fun _ => rfl) le_rfl, calls_peek (fun _ => rfl) le_rfl, Nat.zero_le _⟩,
    fun _ _ u => Nat.not_succ_le_zero 0 (u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).2.1⟩,
  fun _ _ _ u => Bool.false_ne_true ((u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).1 true).1⟩
end Graupel.Keygen.Program.QuantumWire.Witness
