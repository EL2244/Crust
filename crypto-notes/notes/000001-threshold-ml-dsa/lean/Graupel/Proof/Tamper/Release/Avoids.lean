import Graupel.Proof.Tamper.Avoids
import Graupel.Proof.Tamper.Release.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the layer guard sends no step of resharing and no list -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common
open Graupel.Proof.Up (calls_digest calls_steer calls_streams)
open Graupel.Proof.Two
open Graupel.Proof.Two.Up.Held (Rosters Ask)
namespace Avoids
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S)
theorem profile_guard : (Graupel.Release.guard R).Profile Ask.isOra Ask.isOra id := by
  rintro (_ | ⟨z | _ | _ | _ | _, r, n⟩ | _ | _) s hx <;> try cases hx
  exact ⟨Graupel.Release.ask (.sum (.ora z) r n), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem free_guard : Free (Graupel.Release.guard R) hands hands := by
  have up (z) : Law.Calls (onBelow hands) (Graupel.Release.top (S := S) z) 0 := calls_call _ le_rfl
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
    exacts [calls_add (n := 0) (m := 0) (calls_digest up ..) fun _ => Law.calls_map.2 (calls_steer up ..), trivial]
  case sum.close =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    split
    exacts [Law.calls_map.2 (calls_digest up ..), trivial]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end Avoids
theorem avoids : Avoids := fun E _ T N C _ B free i => by
  have a : Free (guard E T N C) (onBelow hands) (onBelow hands) := by
    refine (Avoids.free_guard _).passing fun _ _ => ?_; trivial
  rw [resharing_eq] at free ⊢
  exact a.run free i
end Graupel.Tamper.Release
