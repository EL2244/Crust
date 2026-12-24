import Sylvanite.Proof.Math.Passwords.Aided.RaidTag
import Sylvanite.Proof.Math.Passwords.Crowd.RaidMain
import Sylvanite.Proof.Math.Passwords.InstRaid
/-!
Helpers for hardening with several victims and offline search: `Site.ticked` adds `m` to the count stored with a
site's corruption, with its laws, and `junkOp` is an empty load.
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Harden
open Sylvanite.Comp hiding pure
variable {n : ℕ} {K St SK α γ : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

def Site.ticked (m : ℕ) (s : Site K St SK) : Site K St SK := { s with corrupt := s.corrupt.map (Prod.map id (· + m)) }

theorem Site.ticked_zero (s : Site K St SK) : s.ticked 0 = s := by
  simp only [Site.ticked, add_zero, show Prod.map id (fun x : ℕ => x) = (id : Bytes × ℕ → _) from rfl, List.map_id]
theorem Site.ticked_add (s : Site K St SK) (a b) : (s.ticked a).ticked b = s.ticked (a + b) := by
  simp [Site.ticked, Function.comp_def, Prod.map, add_assoc]

variable [Channel]

def junkOp : Op := .load [] []

end Sylvanite.Pw.Raid
