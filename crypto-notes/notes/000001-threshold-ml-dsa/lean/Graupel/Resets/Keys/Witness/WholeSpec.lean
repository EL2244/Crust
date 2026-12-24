import Graupel.Resets.Keys.Statement.Whole
import Graupel.Resets.Keys.Witness.Spec
/-! # Graupel under copies, after influenced keys: the game on both forms can be played and won

The programs are those of Spec, with a fixed choice and a fixed change. The first claim shows the share that an honest
process holds after a change in the second form. The second shows that the goal can be reached after a change in either
form. No claim here runs a step after the start, and the limits of Spec hold here too. -/
noncomputable section
namespace Graupel.Resets.After.Whole.Control
open Classical Finset Function Common
open Common (Game)
open Graupel.Resets.After.Control (around passes Counted)
open Graupel.Resets.Control (breaker)
open Graupel.Tamper (away)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- The chance that the output and the last state meet P, in the game on both forms with this test as its verdict. -/
def reach (P : α → Play E → Prop) (A : Given E → Prog (Call S) (Reply S) α) : ℝ :=
  Game.chance { game S F T N C (opened F C) with last := fun a (g : Play E × Unit) => pure (decide (P a g.1)) } A
/-- After a change in the second form, a start makes one process, which holds the multiple away i of the opening key plus
the named value. -/
def Held : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c (d : Change) (x : Start), d.whole → x.party ∉ C →
  x.party ∈ x.task.signers → T ≤ #x.task.signers → (∀ k ∈ x.task.signers, k.val < N) →
  reach S F T N C (fun (r : Output) last => (∃ u, r = .coinCommitment u) ∧ ∃ p, last.world.procs = [p] ∧ p.start = x ∧
    p.state.secrets.share = away C x.party • ringElement last.κ.ok + d.shares x.party)
    (fun y => around S c d (fun _ => call (Move.start x)) y.1) = 1
/-- With four calls of the hash, the forger wins at each count exactly if the keys pass the test. -/
def Won : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C c d msg,
  let A : Adversary S E := fun y => around S c d (breaker ·.pk msg) y.1
  Bounded A 4 2 ∧ ∀ r, Counted F C r → forge S F T N C r A = passes S c d
def Claims : Prop := Held ∧ Won
end Graupel.Resets.After.Whole.Control
