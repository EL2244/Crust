import Graupel.Proof.IdealKeygen.Known
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the layers send no step of resharing and no list -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Function Common Common.Threshold
open Graupel.Proof.Up (calls_digest calls_streams)
open Graupel.Proof.Two
open Graupel.Proof.Two.Up.Held (Rosters Ask)
open Graupel.Tamper (Free hands handsOp handsCall free_silent free_control free_toHanded resharing_eq)
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S)
theorem profile_guard : (Release.Marks.guard R).Profile Ask.isOra Ask.isOra id := by
  rintro (_ | ⟨z | _ | _ | _ | _, r, n⟩ | _ | _) s hx <;> try cases hx
  exact ⟨Release.ask (.sum (.ora z) r n), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem free_guard : Free (Release.Marks.guard R) hands hands := by
  have up (z) : Law.Calls (onBelow hands) (Release.top (S := S) z) 0 := calls_call _ le_rfl
  refine ⟨fun _ => trivial, fun x s hx => Law.calls_map.2 ?_, fun _ _ => trivial⟩
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩, r, n⟩ | q | ⟨p, ρ⟩
  case hand => exact (hx rfl).elim
  case list => exact (hx rfl).elim
  case sum.more =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    cases y
    exacts [trivial, calls_add (n := 0) (m := 0) (up _) fun _ => Law.calls_map.2 (calls_streams up ..)]
  case sum.moment =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    split
    swap; · trivial
    exact calls_add (n := 0) (m := 0) (calls_digest up ..) fun _ => Law.calls_map.2 (calls_add (m := 0) (calls_each (n := 0) fun _ => up _)
      fun _ => Law.calls_map.2 (calls_each (n := 0) fun _ => Law.calls_map.2 (up _)))
  case sum.close =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    split
    exacts [Law.calls_map.2 (calls_digest up ..), trivial]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end
theorem avoids : Avoids := fun E F T N o C A _ _ _ i => by
  have a : Free (toWide F T N o C) (onBelow (onBelow fun _ => false)) (onBelow (onBelow handsCall)) := by
    refine IdealKeygen.Free.relayed (free_silent.passing fun _ _ => ?_); exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (control F T N o C) (onBelow (onBelow handsCall)) (onBelow (onBelow handsOp)) := by
    refine IdealKeygen.Free.relayed ((free_control ..).passing fun _ _ => ?_); trivial
  have c : Free (toHanded F T N o C) (onBelow (onBelow handsOp)) (onBelow (onBelow hands)) := by
    refine IdealKeygen.Free.relayed ((free_toHanded ..).passing fun _ _ => ?_); trivial
  have d : Free (guard E T N o C) (onBelow (onBelow hands)) (onBelow (onBelow hands)) := by
    refine IdealKeygen.Free.relayed ((free_guard _).passing fun _ _ => ?_); trivial
  rw [resharing_eq]
  exact d.run (c.run (b.run (a.run fun i => Proof.Whole.calls_unmarked
    (by rintro ((_ | _) | _) <;> exact Bool.false_ne_true) (A i)))) i
end Graupel.Turns.Keys.Strong.Plain
