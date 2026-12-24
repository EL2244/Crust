import MoulinCores.Statement.Quantum
import Common.Tools.Calls
import Quantum.Lift.Proof.Recipe

/-! # A quantum adversary that meets the premises -/
noncomputable section
namespace MoulinCores.Witness
open Common Quantum Classical
variable (p : Profile)

/-- The code of an answer: the answer itself for the hash. -/
def code : (x : Bytes ⊕ Call p) → Two (fun _ => Out) Call.Reply x → Out | .inl _, o => o | .inr _, _ => 0
/-- One slot on two inputs of the hash. -/
abbrev slot : Regs := { X := Bool, V := Out, W := Unit, K := 1 }
/-- One vector of the basis. -/
def point (z : slot.Basis) : ℂ := if z = (fun _ => true, 0, ()) then 1 else 0
theorem mass_point : mass point = 1 := by
  refine (Finset.sum_eq_single_of_mem ((fun _ => true, 0, ()) : slot.Basis) (Finset.mem_univ _) fun z _ hz => ?_).trans ?_
  · rw [point, if_neg hz]; simp
  · rw [point, if_pos rfl]; simp
/-- It asks for the key, calls the hash once in superposition, and outputs a fixed pair. -/
def oneCall : MoulinCores.Attacker p :=
  ⟨slot, point, fun _ => .ask (.inr .key) fun _ =>
    .layer Finset.univ (fun b => .ask (.inl (if b then [0] else [1])) fun o => .ret (code p _ o)) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩

/-- The premises of the claims on quantum adversaries hold together, at one quantum call in one layer and one other call. -/
theorem quantum_met : (oneCall p).Usual Sum.isLeft (code p) 1 1 0 ∧ (oneCall p).Caps Sum.isLeft 1 1 1 0 ∧
    Sends Sum.isLeft (oneCall p).shadow 1 := by
  have u : (oneCall p).Usual Sum.isLeft (code p) 1 1 0 :=
    ⟨mass_point, fun _ => ⟨le_rfl, fun _ => ⟨fun b => ⟨_, rfl, rfl⟩, (Finset.card_univ.trans (Fintype.card_fin 1)).le, le_rfl, trivial⟩⟩⟩
  refine ⟨u, usualCaps _ _ _ _ _ _ _ _ _ _ u, fun _ => ⟨le_rfl, fun _ => ?_⟩⟩
  have one (b : Bool) : Law.Calls (fun x : Bytes ⊕ Call p => !x.isLeft) (.ask (.inl (if b then [0] else [1])) fun o => .ret (code p _ o) :
      Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) Out) 0 := ⟨le_rfl, fun _ => trivial⟩
  exact Hop.calls_le (m := 0) (Law.calls_map.2 (Hop.calls_each fun _ => one _)) (fun _ => trivial) (by simp)

end MoulinCores.Witness
