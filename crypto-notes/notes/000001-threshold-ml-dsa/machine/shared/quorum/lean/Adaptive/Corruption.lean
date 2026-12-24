import Moulin.Clock
import Moulin.Sound
/-! The game of Moulin/Game, where parties are also corrupted during the play. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y)

/-- A command of the game C, or the corruption of a party. -/
inductive Adaptive (C : Type) where | base (c : C) | corrupt (p : Id)
/-- All that a party holds: its secret, its stored shares with both parts, and the stores of all its processes, clones included. -/
structure Loot (σ : Type) where
  secret : Bytes
  files : List (Id × Bytes × Bytes)
  stores : List σ
def corruption (W : Num → Com) (p : Id) (d : Num) : Com := { W d with bad := if d = p.1 then p.2 :: (W d).bad else (W d).bad }
def Corruptible (W : Num → Com) (p : Id) : Prop := Honest W p ∧ (W p.1).bad.length < (W p.1).f
variable {Q σ : Type} (m : Machine Q σ)
def World.loot (w : World σ) (p : Id) : Loot σ := ⟨w.secret p, w.files.filter (·.1 = p), (w.procs.filter (·.who = p)).map (·.store)⟩
/-- The party whose process or stored share the command uses. -/
def World.actor (w : World σ) : Cmd Q → Option Id
  | .start p .. | .hear p _ => some p
  | .call h .. | .copy h _ => w.procs[h]?.map (·.who)
  | _ => none
/-- While no process names the committee of p, the key of p is struck, and p may claim another. -/
noncomputable def World.shed (w : World σ) (p : Id) : World σ :=
  if ∀ P ∈ w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 then { w with ek := E2E.upd w.ek p none, secret := E2E.upd w.secret p [] } else w
/-- The family, the world, and what a game keeps beside it. -/
abbrev State (σ τ : Type) := (Num → Com) × World σ × τ
/-- The game st, whose command c acts as cmd c, with the family as state. A party that is corrupted takes no call; its stored shares and
processes stay as they were. A corruption beyond the bound changes nothing. -/
noncomputable def adaptive {C τ : Type} (cmd : C → Option (Cmd Q)) (st : (Num → Com) → World σ × τ → C → Prog Q Y (Ans × World σ × τ))
    (s : State σ τ) : Adaptive C → Prog Q Y ((Ans ⊕ Loot σ) × State σ τ)
  | .base c => if ∀ p ∈ (cmd c).bind s.2.1.actor, Honest s.1 p then (st s.1 s.2 c).map fun r => (.inl r.1, s.1, r.2) else .ret (.inl (.seen []), s)
  | .corrupt p => .ret (if Corruptible s.1 p then (.inr (s.2.1.loot p), corruption s.1 p, s.2.1.shed p, s.2.2) else (.inl (.seen []), s))
/-- step, with nothing beside the world. -/
noncomputable def step0 (W : Num → Com) (s : World σ × Unit) (c : Cmd Q) : Prog Q Y (Ans × World σ × Unit) := (step m W s.1 c).map fun r => (r.1, r.2, ())
def Timed.cmd : Timed Q → Option (Cmd Q) | .tick _ => none | .base c => some c
/-- The game, with the record of calls, and with the clock. -/
noncomputable def stepA := adaptive some (step0 m)
noncomputable def stepLA := adaptive some (stepL m)
noncomputable def stepTA (C : Clock) := adaptive Timed.cmd (stepT m · C)
/-- The chance that A wins the game with these steps, start and test, over lazily drawn oracles. -/
noncomputable def chance {C R W F : Type} (step : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (A : Prog C R F) : Rat :=
  (((A.via step w).bind fun r => won r.1 r.2).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- A corruption costs n. -/
def Adaptive.cost {C : Type} (f : C → Nat) (n : Nat) : Adaptive C → Nat | .base c => f c | .corrupt _ => n
/-- Replies to round 1. -/
def Cmd.isFirst : Cmd Q → Nat | .call _ .first .. => 1 | _ => 0
end Threshold.Moulin
