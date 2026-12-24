import Quantum.Lift.Proof.Further
import Quantum.Lift.Witness.Ladder
/-! # The premises on many keys can be met at the types of ML-DSA-65 -/
noncomputable section
namespace Quantum.FurtherWitness
open Classical Common Common.Ladder Lifting
abbrev W := World.romWith (Z := Empty) (V := fun _ => Unit) fun z => z.elim
abbrev Γ := W.mldsa true Stock.key 814 55
/-- It asks for a signature under one key, opens that key, and queries the hash at two strings in one layer. -/
def forger : Attacker (Fin 2 → Γ.PK) ((W.Q ⊕ Fin 2 × Bytes) ⊕ Fin 2)
    (Two (Two W.R fun _ => Option Γ.Sig) fun _ => Γ.SK) (Fin 2 × Bytes × Γ.Sig) :=
  ⟨LadderWitness.regs, fun z => if z = (0, 0, ()) then 1 else 0, fun _ => .ask (.inl (.inr (1, []))) fun _ => .ask (.inr 1) fun _ =>
    .layer {0} (fun x => .ask (.inl (.inl (.inl [x.castLE (by decide)]))) .ret) (.ret (0, [], ⟨[], 0, fun _ => false⟩))⟩
def code : (x : (W.Q ⊕ Fin 2 × Bytes) ⊕ Fin 2) → Two (Two W.R fun _ => Option Γ.Sig) (fun _ => Γ.SK) x → Out
  | .inl (.inl (.inl _)), o => o
  | .inl (.inl (.inr _)), _ => 0
  | .inl (.inr _), _ => 0
  | .inr _, _ => 0
/-- The forger meets the premises of ManyStockQuantum with one query and two messages. -/
def Met : Prop := let o := Sum.elim Sum.isLeft fun _ => false
  forger.Usual o code 1 1 0 ∧ Sends o forger.shadow 2
theorem met : Met := by
  refine ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨_, rfl, rfl⟩, le_rfl, le_rfl, trivial⟩⟩⟩⟩, fun _ => ?_⟩
  · show ∑ z : LadderWitness.regs.Basis, ‖if z = (0, 0, ()) then (1 : ℂ) else 0‖ ^ 2 = 1
    rw [Finset.sum_eq_single (0, 0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
  · exact ⟨by decide, fun _ => ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0)
      (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩) (by simp)) fun _ => trivial⟩⟩
end Quantum.FurtherWitness
