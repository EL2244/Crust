import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelpedBatch.Slots
/-! # The two programs of key generation

`KeyCircuit` asks the shows of the model's batch 1 and `Sigmas` those of its batch 2, on one lane and on any opened values, pair
by pair. The crate keeps each `σᵢ` by slot, as batch 2 gives it, where the model's helper turns it into coefficients (`sigmaOf`). -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- What batch 1 leaves: void, or the points of `s₁`, `s₂`, the bytes of `ρ` and the coin's sharings. -/
def Drew (p : keycircuit.KeyCircuit) : Option (Key.Out1 Fq) → Prop
  | none => keycircuit.KeyCircuit.impl.void p ⦃ b => b = true ⦄
  | some o => keycircuit.KeyCircuit.impl.void p ⦃ b => b = false ⦄ ∧
      keycircuit.KeyCircuit.impl.s p ⦃ s => Holds s.val (ofFn o.s1 ++ ofFn o.s2) ⦄ ∧
      keycircuit.KeyCircuit.impl.rho p ⦃ s => Holds s.val (ofFn o.rho) ⦄ ∧ p.coins ⦃ s => Holds s.val (ofFn o.coins) ⦄
/-- The vectors `l` hold, for each holder, 256 elements by their coordinates. -/
def BySlot {N : ℕ} (l : List (alloc.vec.Vec (extension.Ext 11#usize))) (x : Fin N → Fin 256 → Fin 11 → Fq) : Prop :=
  List.Forall₂ (fun v i => HoldsF v.val (ofFn fun p => elem (x i p))) l (List.finRange N)
/-- The counts of the two batches. -/
def keySizes : Sizes := ⟨5920, 5640, 5904⟩
def productSizes (N : ℕ) : Sizes := ⟨0, N * 256 * 11, 0⟩

/-- **The programs**, at any point `t`, the second for 1 to 1,024 holders. -/
def KeyPrograms : Prop := Wide → ∀ t : Fq,
  keycircuit.KeyCircuit.new ⦃ p =>
    Implements (At 1 t) keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram keySizes Drew p (Key.circuit (At 1 t)) ⦄ ∧
  ∀ N (K : Fin N → Fin 284 → Fin 11 → Fq) (base : Fin 256 → Fin 11 → Fq) (k sigma : alloc.vec.Vec _), 1 ≤ N → N ≤ 1024 →
    BySlot k.val (fun i p => K i (slotOf p)) → HoldsF sigma.val (ofFn fun p => elem (base p)) →
    keycircuit.Sigmas.new k sigma ⦃ p => Implements (At 1 t) keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram (productSizes N)
      (fun p x => p.sigmas ⦃ s => BySlot s.val x ⦄) p (Key.products (At 1 t) slots N K base) ⦄
end Refine.GyreHelpedBatch
