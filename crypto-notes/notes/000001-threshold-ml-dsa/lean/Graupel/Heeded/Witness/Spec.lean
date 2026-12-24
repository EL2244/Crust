import Graupel.Heeded.Statement.Release
import Graupel.Witness.RunSpec
/-! # Graupel: the stricter game is won after a refused command

The adversary sends one command to reshare to an honest party, toward a committee with no member and threshold 0, and
then forges with unbounded time (Control.breaker). -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- One command to reshare to party i, then a forgery on msg. -/
def spoiler (i : Party) (msg : Bytes) : Adversary F T N := fun y => do
  let _ ← call (Move.step (S := scheme F T N) i 0 (.inl (.reshare ⟨y.1.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))))
  Control.breaker F T N y.1.pk msg
/-- Beside T - 1 corrupt members, the adversary has chance 0 in Graupel's games and chance 1 in the stricter games, at the
first online round, at the last message and at a true release. It makes four oracle calls and sends one message. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) i msg, #C + 1 = T → i ∉ C →
  (∀ j ∈ insert i C, j.val < N) → let A := spoiler F T N i msg
  Bounded F T N A 4 1 ∧ (∀ moment, Graupel.forge F T N moment C A = 0 ∧ forge F T N C moment A = 1) ∧
    Release.forge F T N C A = 0 ∧ forgeRelease F T N C A = 1
open Release.Marks in
/-- The same adversary, with its one signature as a list or as a pair, wins the stricter one-more, list, point and strong
goals at a true release with chance 1, and in the clear with chance 1 - ε or more. Beside T - 1 corrupt members it has
chance 0 at the goal by points in the game as it stands. -/
def WonMarked : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) i msg, #C < T →
  let A : ManyAdversary F T N := fun y => (fun f => (f.origin, f.msg, List.replicate 1 f.sig)) <$> spoiler F T N i msg y
  let A' : StrongAdversary F T N := fun y => (fun f => (f, f.sig)) <$> spoiler F T N i msg y
  (∀ win ∈ [moreGoal F T N, listGoal F T N, pointGoal F T N], successMarked F T N C win A = 1 ∧
    ∀ ε, 0 ≤ ε → E.Correct ε → 1 - ε ≤ Heeded.successClear F T N C win A) ∧
  (successMarked F T N C (strongGoal F T N) A' = 1 ∧
    ∀ ε, 0 ≤ ε → E.Correct ε → 1 - ε ≤ Heeded.successClear F T N C (strongGoal F T N) A') ∧
  (#C + 1 = T → i ∉ C → (∀ j ∈ insert i C, j.val < N) → forgePoints F T N C A = 0)
end Graupel.Heeded
