import Quantum.Lift.Proof.Recipe
import Common.KeyOnly.Witness.Echo
/-! # The premises can be met at the types of ML-DSA-65 -/
noncomputable section
namespace Quantum.LadderWitness
open Classical Common Common.KeyOnly
/-- One slot over two inputs, with answers in the group of 256 bytes. -/
abbrev regs : Regs := { X := Fin 2, V := Out, W := Unit, K := 1 }
/-- A forger that asks the signer once, queries the hash at two strings in one layer, and outputs a fixed pair. -/
def forger (C : Caps) : Attacker Unit (Bytes ⊕ (Witness.echo C).Call) (Two (fun _ => Out) (Witness.echo C).Reply) (Bytes × Sig) :=
  ⟨regs, fun z => if z = (0, 0, ()) then 1 else 0, fun _ => .ask (.inr (some [])) fun _ =>
    .layer {0} (fun x => .ask (.inl [x.castLE (by decide)]) .ret) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩
def code (C : Caps) : (x : Bytes ⊕ (Witness.echo C).Call) → Two (fun _ => Out) (Witness.echo C).Reply x → Out
  | .inl _, o => o
  | .inr _, _ => 0
/-- It meets the premises of the recipe with one query and one message, so its solvers make one query each. -/
def Met : Prop := ∀ C, (forger C).Usual Sum.isLeft (code C) 1 1 0 ∧ Sends Sum.isLeft (forger C).shadow 1 ∧
  SolversQuantum (forger C) (fun _ o => o) 1 1 4 (toNma (Witness.echo C))
theorem met : Met := fun C => by
  have c : (forger C).Usual Sum.isLeft (code C) 1 1 0 := by
    refine ⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨_, rfl, rfl⟩, le_rfl, le_rfl, trivial⟩⟩⟩
    show ∑ z : regs.Basis, ‖if z = (0, 0, ()) then (1 : ℂ) else 0‖ ^ 2 = 1
    rw [Finset.sum_eq_single (0, 0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
  have s : Sends Sum.isLeft (forger C).shadow 1 := fun _ =>
    ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0) (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (by simp)) fun _ => trivial⟩
  exact ⟨c, s, (Lifting.recipeQuantum _ C Stock.key (fun _ => True) [] 1 1 (forger C) (code C) 1 1 0 1 1
    (Witness.premises_met C).2.1 s c).1⟩
end Quantum.LadderWitness
