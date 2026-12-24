import Graupel.Turns.Crew.Proof.Counted
import Graupel.Turns.Keys.Proof.FormZero.Plan
/-! # After key generation, form 0 by turns: the calls of the wrapper -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero.Wrap
open Classical Function Common Common.Threshold
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_ite costs_elim costs_via)
open Graupel.Turns.Crew (Sizes Paid paid_read pays_toGraupel costs_run costs_two)
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} (o : Origin) (C : Finset Party) {d g : ℕ}

theorem paid_listing (x s) : Paid d g ((listing F Z C (Crew.toGraupel F Z C).last).host x s)
    (if Move.isOracle x then d else 17920 * d + g) := by
  have rest (x c) (b : Bool) (l) : Paid d g ((fun r => (r.1, r.2, b, l)) <$> ((Crew.toGraupel F Z C).host x c).via
      fun | .inl y => call (Sum.inl y) | .inr z => moved Crew.read l z) (if Move.isOracle x then d else 17920 * d + g) := by
    refine costs_map (costs_via ?_ ((pays_toGraupel C).host x c))
    rintro (y | _ | _ | _)
    exacts [costs_call _ le_rfl, paid_read _, paid_read _, costs_elim (paid_read _) fun _ => paid_read _]
  obtain ⟨c, b, l⟩ := s
  rcases x with (z | q) | _ | _ | _ <;> cases b <;> first | exact rest .. | exact costs_then (paid_read _) (Nat.zero_le _)
theorem pays_wrapping : Pays (wrapping F Z o C (Crew.toGraupel F Z C).last) (fun x => if isOracle o x then d else g) 0
    (fun x => if isOracle o x then d else 17920 * d + g) 0 (d + d) := by
  refine ⟨fun _ => trivial, ?_, fun _ _ => costs_via ?_ ((pays_toGraupel C (g := g)).last ..)⟩
  · rintro ((x | x) | x) s
    · refine costs_ite (fun _ => costs_map (costs_via ?_ (paid_listing C x s.2))) trivial
      rintro (_ | _) <;> exact costs_call _ le_rfl
    all_goals exact costs_map (costs_call _ (Nat.le_add_left ..))
  · rintro (_ | _) <;> exact costs_call _ le_rfl
theorem _root_.Graupel.Turns.Keys.FormZero.counted : Counted := fun _ F Z o C A qH M h x => by
  have run (d g : ℕ) := costs_run (pays_wrapping (F := F) (Z := Z) o C (d := d) (g := g)) (fun i => costs_two (h i).1 (h i).2) x
  exact ⟨((run 1 0).mono (by omega)).calls fun y => by cases isOracle o y <;> simp,
    ((run 0 1).mono (by omega)).calls fun y => by cases isOracle o y <;> simp⟩
end Graupel.Turns.Keys.FormZero.Wrap
