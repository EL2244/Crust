import Graupel.Proof.Strong.Release.Upward
import Graupel.Proof.Tamper.Avoids
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the calls of the layers that list released attempts -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Common.Threshold
open Graupel.Proof.Up (calls_digest calls_steer calls_streams)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Rosters Ask)
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S)
theorem profile_guard : (Graupel.Release.Marks.guard R).Profile Ask.isOra Ask.isOra id := by
  rintro (_ | ⟨z | _ | _ | _ | _, r, n⟩ | _ | _) s hx <;> try cases hx
  exact ⟨Graupel.Release.ask (.sum (.ora z) r n), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem free_guard : Free (Graupel.Release.Marks.guard R) hands hands := by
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
    exacts [calls_add (n := 0) (m := 0) (calls_digest up ..) fun _ => Law.calls_map.2 ((Law.calls_map (f := Prod.fst)).1
      ((Graupel.Release.Marks.steerAt_fst ..).symm ▸ calls_steer up ..)), trivial]
  case sum.close =>
    refine calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun y => ?_
    split
    exacts [Law.calls_map.2 (calls_digest up ..), trivial]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem counts_listing : Up.Counts (listing F T N C) (onBelow Wide.Call.isOra) (onBelow Wide.Op.isOra) id 32 128 :=
  counts_passing (Graupel.Release.Marks.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial
theorem counts_shares : Up.Counts (shares F T N C) (onBelow Wide.Op.isOra) Commit.Call.isOra id 6 1 :=
  counts_late (Graupel.Release.Marks.counts_shares ..) (fun _ _ => trivial) fun _ _ => trivial
end Graupel.Tamper.Strong
