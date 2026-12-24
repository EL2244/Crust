import Graupel.Proof.Top.KeyChain
import Graupel.Turns.Keys.Proof.FormZero.Counted
import Graupel.Turns.Keys.Strong.Proof.Zero.Plan
/-! # After key generation, the strong forms of form 0 by turns: the calls of the wrapper -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero
open Classical Function Common Common.Threshold
open Graupel.Proof.Whole (Pays costs_call costs_map costs_ite costs_via)
open Graupel.Turns.Crew (Sizes Paid pays_toGraupel costs_run costs_two)
open FormZero (wrapping)
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} (o : Origin) (C : Finset Party) {α β : Type} {d g n : ℕ}

/-- The wrapper with any last step. -/
theorem pays_wrapping {last : α → _ → Crew.Below F Z β} (h : ∀ a s, Paid d g (last a s) n) : Pays (wrapping F Z o C last)
    (fun x => if isOracle o x then d else g) 0 (fun x => if isOracle o x then d else 17920 * d + g) 0 n := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => costs_via ?_ (h ..)⟩
  · rintro ((x | x) | x) s
    · refine costs_ite (fun _ => costs_map (costs_via ?_ (FormZero.Wrap.paid_listing C x s.2))) trivial
      rintro (_ | _) <;> exact costs_call _ le_rfl
    all_goals exact costs_map (costs_call _ (Nat.le_add_left ..))
  · rintro (_ | _) <;> exact costs_call _ le_rfl
theorem counted : Counted := fun _ F Z o C A => ⟨fun qH M h x => by
  have run (d g : ℕ) := costs_run (pays_wrapping (F := F) (Z := Z) o C (d := d) (g := g)
    (last := fun (a : Listed) s => (fun f => (f.origin, f.msg, a.2.2)) <$>
      (Crew.toGraupel F Z C).last ⟨a.1, a.2.1, ⟨[], 0, fun _ => false⟩⟩ s) fun _ _ => costs_map ((pays_toGraupel C).last ..))
    (fun i => costs_two (h i).1 (h i).2) x
  exact ⟨((run 1 0).mono (by omega)).calls fun y => by cases isOracle o y <;> simp,
    ((run 0 1).mono (by omega)).calls fun y => by cases isOracle o y <;> simp⟩,
  fun n h => Key.leaves_run _ h fun a _ u => Proof.Text.leaves_via (Hop.leaves_map (P := fun x : Graupel.Many => x.2.2.length ≤ n)
    (f := fun f : Forgery types => (f.origin, f.msg, a.2.2)) _ fun _ => u) _⟩
end Graupel.Turns.Keys.Strong.Zero
