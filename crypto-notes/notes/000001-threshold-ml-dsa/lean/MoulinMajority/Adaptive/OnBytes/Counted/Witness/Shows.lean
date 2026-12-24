import MoulinMajority.Adaptive.Counted.Witness.Reads
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
/-! # What chunks and the reply to a fall show -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open MoulinMajority.Adaptive.Counted (outputs vec)
open MoulinMajority.Adaptive.Counted.Witness (tabulated_get tabulated_single mem_outputs)
open scoped MoulinMajority.Adaptive.Counted
attribute [local irreducible] Adaptive.Counted.tabulated outputs

theorem chunks : Chunks := fun s => funext fun p => (dif_pos (by have := p.2; dsimp only; omega)).trans (congrArg s (Fin.ext (Nat.div_add_mod ..)))
theorem unvec_vec (x : Vals) : unvec (vec x) = head x := funext fun _ =>
  ite_congr rfl (fun h => (congrArg _ (tabulated_get x h)).trans (decode_faithful _)) fun _ => rfl
theorem lookup_zip {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) (o : α) : ∀ l : List α, (l.zip (l.map f)).lookup o = if o ∈ l then some (f o) else none
  | [] => rfl
  | a :: l => by
    by_cases e : o = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, e, lookup_zip f o l]
theorem shows : Shows := by
  refine ⟨fun G y => ?_, mem_outputs, (⟨0, [], [], []⟩, [(⟨0, by decide⟩, [(0, fun _ => Pi.single (2 ^ 22) 1)], [])]),
    (⟨0, [], [], []⟩, [(⟨0, by decide⟩, [(0, 0)], [])]), fun e => ?_, ?_⟩
  · have e : exposed y = code (α := _ × List (Party G × List (ℕ × List Val) × List (KeyInfo × Val))) ((y.1.seed, y.1.coins, y.1.pairs, y.1.names), y.2.map fun x =>
        (x.1, x.2.1.map fun a => (a.1, outputs.map fun o => vec (a.2 o)), x.2.2.map fun a => (a.1, vec a.2))) := by
      refine congrArg (pair _) ?_
      induction y.2 with
      | nil => rfl
      | cons x l ih => exact congrArg (pair _) ih
    simp only [unexposed, e, decode_faithful, List.map_map, Function.comp_def, unvec_vec, lookup_zip]
    congr; funext x; congr; funext a; congr; funext o
    split_ifs
    exacts [unvec_vec _, rfl]
  · simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e
    exact one_ne_zero ((Pi.single_eq_same ..).symm.trans (congrFun (congrFun e .key) (2 ^ 22)))
  · simp only [exposed, points, List.map_cons, List.map_nil, vec, tabulated_single, Pi.zero_apply]
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
