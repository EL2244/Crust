import Refine.MoulinHelpedSealed.Layer.Proof.Base
/-! # The model's steps around the inner step -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

theorem value_ite {Q : Type} {A : Q → Type} {α : Type} (ans : (q : Q) → A q) (c : Prop) [Decidable c] (p q : Prog Q A α) :
    value ans (if c then p else q) = if c then value ans p else value ans q := by split <;> rfl
theorem value_want (ans : (x : Want G) → x.Ans) (x : Want G) : value ans (want x) = ans x := rfl
theorem asks_due (v s y) : R.asks i keys hedge (.due v s y) = decide (y = R.due i keys v s) := by
  simp only [Reading.asks, Want.real, value_map, value_mapM]; rfl
theorem value_pure {Q : Type} {A : Q → Type} {α : Type} (ans : (q : Q) → A q) (a : α) : value ans (pure a : Prog Q A α) = a := rfl
end Refine.HelpedLayer
