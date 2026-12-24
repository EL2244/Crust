import Graupel.Resets.Statement.Claim
import Graupel.Resets.Witness.CopySpec
import Graupel.Resets.Witness.RunSpec
/-! # Graupel on a chosen source, with no repeat

The game is that of Resets.Statement.Game with another rule in place of the budget: no start, which is a party, a string
and a task, has two processes. The adversary chooses each string from what it has seen, so the source may be known, biased
or its own. It may not copy a process, and it may not give a party one string twice on one task. The rule asks nothing of
the count of honest signers, so it also covers a task with one honest signer beside T - 1 corrupt ones.

A host keeps the rule, whatever its source gives, if it writes a count into the string that it raises on its disk before
step B1 answers, and if neither the disk nor a process is restored or copied. The game reads this as the rule Numbered. It
has no disk, so the write and its order are the host's. With neither rule nor budget a coordinator forges by
copies (Witness/CopySpec). No control here forges by a repeated string alone. -/
noncomputable section
namespace Graupel.Resets.Once
open Classical Finset Function Common
open Graupel.Resets.Copy (gameWith Capped)
variable {E : Evaluator}

/-- No two processes have one start. A copy has the start of its original. -/
def OneStart (w : World E) : Prop := (w.procs.map (·.start)).Nodup
/-- Two processes of one party differ in the count that their strings hold. -/
def Numbered (count : Seed → ℕ) (w : World E) : Prop :=
  w.procs.Pairwise fun p p' => p.start.party = p'.start.party → count p.start.string ≠ count p'.start.string
/-- The chance that A forges within the caps and the rule keep. -/
def forgeUnder (keep : World E → Prop) (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) (A : Adversary E) : ℝ :=
  (gameWith F T N C (fun w => keep w ∧ Capped w) k).chance A
/-- The bound of Resets.Unforgeable under a rule on last states, for each evaluator. -/
def BoundUnder (keep : (E : Evaluator) → World E → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary E) (qH M : ℕ) (k : Count),
    T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded A qH M →
    forgeUnder (keep E) F T N C k A ≤ limit F T N C A k ε qH M
/-- Chosen strings that never repeat at a party on one task cost nothing. -/
def Unrepeated : Prop := BoundUnder fun _ => OneStart
/-- Nor do chosen strings under a count, however the count is read from the string. -/
def UnderCount : Prop := ∀ count : Seed → ℕ, BoundUnder fun _ => Numbered count
/-- The rules do not bar play: a copy breaks both, and a start on a new count keeps both. -/
def RulesReach : Prop := ∀ (E : Evaluator) (w : World E) (count : Seed → ℕ),
  (∀ p ∈ w.procs, ¬ OneStart { w with procs := w.procs ++ [p] } ∧ ¬ Numbered count { w with procs := w.procs ++ [p] }) ∧
  ∀ p : Process E, Numbered count w → (∀ p' ∈ w.procs, count p'.start.string < count p.start.string) →
    Numbered count { w with procs := w.procs ++ [p] } ∧ OneStart { w with procs := w.procs ++ [p] }
/-- The goal can be reached under both rules: the forger with unbounded time of Witness/RunSpec wins at each count. -/
def GoalReached : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C msg count k,
  forgeUnder OneStart F T N C k (fun y => Control.breaker y.1.pk msg) = 1 ∧
    forgeUnder (Numbered count) F T N C k (fun y => Control.breaker y.1.pk msg) = 1
end Graupel.Resets.Once
