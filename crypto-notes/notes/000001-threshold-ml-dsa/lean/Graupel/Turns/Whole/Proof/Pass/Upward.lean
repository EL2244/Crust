import Graupel.Proof.Release.Upward
import Graupel.Turns.Whole.Proof.CountShares
import Graupel.Turns.Whole.Proof.Pass.Plan
open Common.Hop Graupel.Proof
/-! # Graupel with tokens: the calls of the game on single attempts, for the count at a pass -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
open Graupel.Proof.Up (Counts calls_narrow)
open Graupel.Release (recorded_profile recorded_steps brief_against)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Tokens.Links S) (C : Sign.Caps) (H : ℕ)

theorem counts_control : Counts (control R N C) Tokens.Call.isOra Tokens.Op.isOra id 32 128 :=
  have k := Tokens.counts_control R N C Sign.Output
  ⟨k.some.elim fun s => ⟨(s, [])⟩, recorded_profile k.profile fun x _ _ _ h => (by cases x <;> first | rfl | cases h),
    recorded_steps k.calls fun _ _ _ _ => trivial, recorded_steps k.sends fun _ _ _ _ => trivial⟩
theorem counts_shares : Counts (shares R N C H) Tokens.Op.isOra Commit.Call.isOra id 6 1 :=
  have k (l) := Tokens.counts_shares R N C H (fun (a : Sign.Output) _ _ => a) (brief_against (E := E) l)
  ⟨(k []).some, (k []).profile, ⟨(k []).calls.first, (k []).calls.host, fun _ s i => (k _).calls.last _ s i⟩,
    ⟨(k []).sends.first, (k []).sends.host, fun _ s i => (k _).sends.last _ s i⟩⟩
theorem upward_holds : Upward := fun C H E S R N A u x e M l => by
  have k := counts_control R N C; have k' := counts_shares R N C H
  have s := k.sent l.sends
  have room : 6 * (128 * (M + 2) + 2) ≤ Up.own M - 32 * (M + 2) := by unfold Up.own; omega
  refine ⟨calls_narrow (fun y hy => ?_) (Law.calls_mono (k'.sent s ()) (one_mul _).le), k'.gains s room (k.gains l.sends le_rfl l.gains), ?_⟩
  · cases y <;> first | rfl | cases hy
  · exact (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k'.some k'.profile (k'.own s room)
      ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ id _ _ _ _ k.some k.profile (k.own l.sends le_rfl) l.parts)
end Graupel.Turns.Whole.Pass
