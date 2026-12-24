import Graupel.Statement.Strong.Release.Seeded
import Graupel.KeySeed.Refused.Statement
import Common.Threshold.Refused.Statement.Staged
/-! # Graupel with a key from a seed, quantum and strong forms: a command to reshare counts for nothing

The game logs a command to reshare, though each party refuses it and no step reads its old committee. Such commands
toward one committee that the model does not bear, in one session, make the key count as lost once they reach T together
with the corrupt parties. Here the goal is read on the log in which each command to reshare names, as its old committee,
one with no party and threshold 1, from which no move is agreed. On such a log a key is protected exactly if it was born
and its first committee has fewer than T corrupt parties (Common.Threshold.Refused.swap_plain). The bounds are those of
the game as it stands, at the adversary behind the swap of Common/Threshold/Refused/Statement/Staged, which keeps no state
and makes one call for each call. Each such command still uses its run number and counts as a message. No witness in this
folder plays the loss or a win of the stricter game.

The swap passes the calls of the expansion on. The claims bound the chances with seeds alone, and the figures of
Statement/Strong/Release/Seeded and of KeySeed stand. The halves with direct draws are not restated. KeySeed.Refused.carries
has plain forgery with direct draws, and Graupel/Heeded treats part of them for another win, the log without refused
commands, behind the sieve. No claim here covers the seeded count at a pass on request or the seeded adaptive bounds. -/
noncomputable section
namespace Graupel.KeySeed.Refused.Seeds
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Release.Marks
open Graupel.Proof.Solver (oracles)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
/-- The swap, beside the oracles of the expansion. -/
def swap (α : Type) : Quantum.Code (Given E) (Two (Moves F T N) Expand.Ans) α (Given E) (Two (Moves F T N) Expand.Ans) α :=
  swapBy (swapBeside voidMove)
/-- With at most D seeds, the chances on the voided log lie under up (limit ε) on ciphertexts and up (limit (2 ε)) in the clear. -/
def Within (win : List Mark → Goal (scheme F T N) α) (A : Seeker F T N α) (D : ℕ) (ε : ℝ) (up limit : ℝ → ℝ) : Prop :=
  (Release.Marks.keyed F T N C fun l => (win l).voided).seeded D A ≤ up (limit ε) ∧
  (keyedClear F T N C fun l => (win l).voided).seeded D A ≤ up (limit (2 * ε))
/-- The seeded bounds of Graupel.KeySeed.quantumUnforgeable. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumSearcher F T N) (q d h M D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
  (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) →
  let A := unseeded (B.inside (swap F T N _)).shadow
  let Raised (m c : ℝ) : Prop :=
    let limit (ε : ℝ) := quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A + advCollision F T N C A) m (2 ^ (1.21 : ℝ) * c)
    (strictRelease F T N C).seeded D B.shadow ≤ raised q d h D (limit ε) ∧
    (strictClear F T N C).seeded D B.shadow ≤ raised q d h D (limit (2 * ε))
  Raised (Release.machinery F T N C A) (Release.advForgery F T N C A) ∧
  ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, Raised (Release.advOpening F T N C A + Release.advCircular F T N C A +
    x ((Release.Solver.generator F T N C).run A ()) + Release.advLock F T N C A) (y ((Release.Solver.forger F T N C).run A))
/-- The seeded bounds of Graupel.seeded_by_points. -/
def ByPoints : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ classicalKeyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (A : Seeker F T N Many) (qH qS M n D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → A.Calls qH qS → A.Sends M → A.Short n →
  Within F T N C (pointGoal F T N) A D ε (· + loss qS D) fun ε =>
    byPoints F T N C x y (bound (calls (qH + 11 * n) M) ε) n (unseeded ((swap F T N _).run A))
/-- The seeded bounds of Graupel.quantum_seeded_by_points. -/
def QuantumByPoints : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (A : QuantumSeeker F T N Many) (q d h M n D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → A.Counts q d h M → Seeker.Short A.shadow n →
  Within F T N C (pointGoal F T N) A.shadow D ε (raised q d h D) fun ε =>
    byPoints F T N C x y (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε) n (unseeded (A.inside (swap F T N _)).shadow)
/-- The seeded bounds of Graupel.strong_forms_seeded. -/
def Forms : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ classicalKeyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : Seeker F T N Many) n, A.Calls qH qS → A.Sends M → A.Short n →
    let limit (ε : ℝ) := byCount F T N C x y (bound (calls (qH + 7 * n) M) ε) n (unseeded ((swap F T N _).run A))
    Within F T N C (moreGoal F T N) A D ε (· + loss qS D) limit ∧ Within F T N C (listGoal F T N) A D ε (· + loss qS D) limit) ∧
  ∀ A : Seeker F T N (Forgery types × Sig), A.Calls qH qS → A.Sends M → let n := calls (qH + 7) M
    Within F T N C (strongGoal F T N) A D ε (· + loss qS D) fun ε =>
      byHash F T N C x y (bound n ε) (n ^ 2 / 2 ^ 387) (unseeded ((swap F T N _).run A))
/-- The seeded bounds of Graupel.quantum_strong_forms_seeded. -/
def QuantumForms : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (q d h M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : QuantumSeeker F T N Many) n, A.Counts q d h M → Seeker.Short A.shadow n →
    let limit (ε : ℝ) := byCount F T N C x y (quantumBound (d * q + calls (q + (h + 7 * n)) M) ε) n
      (unseeded (A.inside (swap F T N _)).shadow)
    Within F T N C (moreGoal F T N) A.shadow D ε (raised q d h D) limit ∧
    Within F T N C (listGoal F T N) A.shadow D ε (raised q d h D) limit) ∧
  ∀ A : QuantumSeeker F T N (Forgery types × Sig), A.Counts q d h M → let n := calls (q + (h + 7)) M
    Within F T N C (strongGoal F T N) A.shadow D ε (raised q d h D) fun ε =>
      byHash F T N C x y (quantumBound (d * q + n) ε) ((d * q + n) * n / 2 ^ 379) (unseeded (A.inside (swap F T N _)).shadow)
/-- With seeds, the stricter chances are the chances behind the swap. The swap keeps the counts, also around a quantum
adversary, so the claims on solvers apply to the adversary behind it. -/
def Carries : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (D : ℕ),
  (∀ A, (strictRelease F T N C).seeded D A = (atRelease F T N C).seeded D ((swap F T N _).run A) ∧
    (strictClear F T N C).seeded D A = (inClear F T N C).seeded D ((swap F T N _).run A)) ∧
  (∀ α (win : List Mark → Goal (scheme F T N) α) A,
    (Release.Marks.keyed F T N C fun l => (win l).voided).seeded D A = (Release.Marks.keyed F T N C win).seeded D ((swap F T N _).run A) ∧
    (keyedClear F T N C fun l => (win l).voided).seeded D A = (keyedClear F T N C win).seeded D ((swap F T N _).run A)) ∧
  (∀ α (A : Seeker F T N α) qH qS M, (A.Calls qH qS → Seeker.Calls ((swap F T N _).run A) qH qS) ∧
    (A.Sends M → Seeker.Sends ((swap F T N _).run A) M)) ∧
  ∀ α (A : QuantumSeeker F T N α) q d h M, A.Counts q d h M → QuantumSeeker.Counts (A.inside (swap F T N _)) q d h M ∧
    ∀ x, Alike ((swap F T N _).run A.shadow x) ((A.inside (swap F T N _)).shadow x)
/-- The wins are stricter, with seeds. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (D : ℕ),
  let Up {α : Type} (win : List Mark → Goal (scheme F T N) α) : Prop := ∀ A,
    (Release.Marks.keyed F T N C win).seeded D A ≤ (Release.Marks.keyed F T N C fun l => (win l).voided).seeded D A ∧
    (keyedClear F T N C win).seeded D A ≤ (keyedClear F T N C fun l => (win l).voided).seeded D A
  (∀ A, (atRelease F T N C).seeded D A ≤ (strictRelease F T N C).seeded D A ∧
    (inClear F T N C).seeded D A ≤ (strictClear F T N C).seeded D A) ∧
  Up (pointGoal F T N) ∧ Up (moreGoal F T N) ∧ Up (listGoal F T N) ∧ Up (strongGoal F T N)
end Graupel.KeySeed.Refused.Seeds
