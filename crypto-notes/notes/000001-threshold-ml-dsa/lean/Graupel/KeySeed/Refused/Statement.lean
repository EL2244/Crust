import Graupel.KeySeed.Statement
import Common.Threshold.Refused.Statement.Deaf
/-! # Graupel with a key from a seed, at a release: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together with the corrupt
parties. Here the goal is read on the log in which each command to reshare names, as its old committee, one with no
party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born and its
first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of the game
as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Deaf, which keeps no state and
makes one call for each call. No witness in this folder plays the loss or a win of the stricter game.

KeySeed.Models ties each goal of the other games, so Transfer serves their stricter goals. Refused/Seeds has the
quantum bound, the seeded strong, one-more, list and point forms, and the order of the seeded chances. No claim covers the
seeded count at a pass on request or the seeded adaptive bounds. -/
noncomputable section
namespace Graupel.KeySeed.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The game at a true release, with the goal read on the voided log. -/
def strictRelease : Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E))) (Forgery types) :=
  { atRelease F T N C with win f s := (Release.goal F T N s.2).voided f s.1 }
/-- The same with v and b read in the clear. -/
def strictClear : Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E))) (Forgery types) :=
  { inClear F T N C with win f s := (Release.goal F T N s.2.2).voided f s.2.1 }
/-- The bounds of Graupel.KeySeed.unforgeable. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B : Adversary F T N := (scheme F T N).swap.run (unseeded A)
  let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C B + advCollision F T N C B)
    (Release.machinery F T N C B) (2 ^ (1.21 : ℝ) * Release.advForgery F T N C B) + loss qS D
  (strictRelease F T N C).seeded D A ≤ limit ε ∧ (strictClear F T N C).seeded D A ≤ limit (2 * ε)
/-- With direct draws, the stricter chances are the chances behind the swap, which keeps the counts. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (B : Adversary F T N),
  ((strictRelease F T N C).chance B = (atRelease F T N C).chance ((scheme F T N).swap.run B) ∧
    (strictClear F T N C).chance B = (inClear F T N C).chance ((scheme F T N).swap.run B)) ∧
  ∀ qH M, Bounded F T N B qH M → Bounded F T N ((scheme F T N).swap.run B) qH M
/-- The win is stricter: the stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (B : Adversary F T N),
  (atRelease F T N C).chance B ≤ (strictRelease F T N C).chance B ∧ (inClear F T N C).chance B ≤ (strictClear F T N C).chance B
end Graupel.KeySeed.Refused
