import Graupel.Adaptive.Keys.Statement.Signer
import Graupel.Adaptive.Whole.Statement.Claim
/-! # Graupel under adaptive corruption: unforgeability after an altered dealer and after the ideal key generation

The claims take up two parts of proofs/adaptive-graupel.md: the altered dealer of Theorem A, and a coarser form of Lemma 3.
The bound is that of Adaptive/Whole, over the layers of this folder. It holds at five counts: at the opening, at the last
message, by attempts that were answered on the same pad inputs, at a release that is read under the opening key, and, with
2 ε in place of ε, at a release that is read in the clear. No claim gives the last count at one ε. The third count is that
of Lemma 3. No claim states the order of the counts, and no control parts the
third from those beside it. After a real key generation, Theorem B of that file counts answered or opened attempts alone.
The form that reaches a release for a committee with T honest parties, Theorem 2(ii) of proofs/graupel-strong.md, is for static corruption. The choice and
the change count as moves.
With all advantages at zero, ε = 2^(-130.91) and 2^64 moves, the bound is 2^(-125.3) at 2^128 oracle calls, where Theorem A has 2^(-126.3). At 2^84 calls it is
2^(-130.8), and 2^(-129.9) in the clear (all computed).

After the dealer the premise on the evaluator is that of Tamper.Game. After the ideal key generation it is that of
IdealKeygen.Game, and the two problems on the table have errors of width 3.2. The reductions to the hash and to these two
problems then draw from the sampler that the adversary names, so their terms have content only where the sampler is code.
All reductions read the centre of Γ that it names, a vector of reals.

The second claim is not Lemma 3 itself. There honest code reads the PRF under honest keys from a private table, and the
game aborts at a collision of the hash. Here the keys are real, and the bound pays for a collision and for a search for the
key of a pair. No claim carries this bound to the game of Lemma 3, and Hidden has a form with these two changes. The claims
Seeds and Random, which IdealKeygen.Game cites, are for static corruption, so ρ and the seed of the table from one coin
have no claim here.

The claims are in the random oracle model, with the PRF as one more random oracle, and for classical adversaries alone. A
forgery counts only if the changed table has short errors, and an evaluator that passes no block meets each premise. One
change serves all honest parties, and they go on signing on a table that fails the test. With changed shares a lock need
not open for a coordinator that does not know the change, and the message can then count as signed all the same. The
claims end at key-only forgery with all of t shown, and Corollaries takes them to MLWE and SelfTargetMSIS. The other
limits are those of Adaptive.Whole.Statement.Claim, Tamper.Release.Claim and Release.Clear. A dealer on seeds, resharing
and the protocol of key generation are not covered. -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) (A : Adversary S F T N)

/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central : Caller S := (toSign S E T).run ((imitate S F T N).run ((front S F T N).run A))
/-- The chance that the reduction finds a collision of the hash. -/
def advCollision : ℝ := collision F ((toCollision S F T N).run A ())
/-- Marks the calls of oracles. -/
abbrev isOracle : Call S F T N → Bool := onBelow (onBelow Move.isOracle)
/-- A makes at most qH oracle calls, those of the PRF among them, and at most M other moves. -/
def Bounded (qH M : ℕ) : Prop := ∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M
variable (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The bound for the count that rel chooses, where table gives the two terms on the table. -/
def limit (rel : Bool) (ε : ℝ) (qH M : ℕ) : ℝ := let B := central F T N A
  bound (calls qH M) ε (advCollision F T N A + calls qH M / 2 ^ 256) (table rel B + advGenerator rel D B + advLock rel D B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)
/-- The five counts, under the premise Correct on the evaluator. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) ε qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  forge S F T N .opened A ≤ limit F T N A D table false ε qH M ∧ forge S F T N .answered A ≤ limit F T N A D table true ε qH M ∧
  forgeBy S F T N Answered A ≤ limit F T N A D table true ε qH M ∧ forgeBy S F T N Opens A ≤ limit F T N A D table true ε qH M ∧
  forgeBy S F T N Clear A ≤ limit F T N A D table true (2 * ε) qH M
/-- The bounds after a dealer whose output is altered. -/
def Altered : Prop := Bounds dealt Dealt.table Tamper.Correct
/-- The bounds after the ideal key generation. -/
def AfterIdeal : Prop := Bounds drawn Ideal.table IdealKeygen.Correct
end Graupel.Adaptive.After
