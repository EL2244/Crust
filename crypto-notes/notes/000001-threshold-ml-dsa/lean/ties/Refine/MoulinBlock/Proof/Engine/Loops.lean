import Refine.MoulinUnaided.Proof.Engine.Loops
import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinBlock.Proof.Engine.Params
/-! # Loops that push or overwrite, and small facts on the engine's constants -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (push_loop set_loop push_val base_val low_base holds_slice short_of names)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable {σ α β : Type}
theorem lengths_eq : engine.long.lattice.LENGTHS = ok (Array.make 4#usize [6144#usize, 32768#usize, 16384#usize, 5376#usize]) := by
  have : engine.long.lattice.LENGTHS ⦃ a => a = Array.make 4#usize [6144#usize, 32768#usize, 16384#usize, 5376#usize] ⦄ := by
    unfold engine.long.lattice.LENGTHS engine.params.RANK ring.ESCROW ring.N ring.BASE
    rw [counts.2.2.2.2]; step*
    exact Std.Array.ext _ _ (by simp; scalar_tac)
  obtain ⟨r, e, h⟩ := spec_imp_exists this; rw [e, h]
theorem signers_facts (D : Scene G) : (signers D).length = D.T ∧ (signers D).Nodup ∧ ∀ i, i ∈ signers D ↔ i ∈ D.t.old :=
  ⟨length_sort _, sort_nodup _ _, fun _ => mem_sort _⟩
end Refine.MoulinBlock.Engine
