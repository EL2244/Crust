import Graupel.Resets.Keys.Statement.Layers
import Graupel.Resets.Statement.Claim
/-! # Graupel under copies: unforgeability after an altered dealer and after the ideal key generation

The first claim is the part of Theorem 1 in proofs/resets-graupel.md that speaks of a dealer whose output is altered. The second takes the
ideal key generation in place of the dealer. The bound is that of Resets.Statement.Claim, over the layers of this folder
and the solvers of Adaptive.Keys.Statement.Signer. It holds at five counts: at the opening, at the last message, by attempts
that were answered on the same pad inputs, at a release that is read under the opening key, and, with 2 ε in place of ε,
at a release that is read in the clear. The four later counts share the reductions of the release under the opening key.
The third count is that of proofs/graupel-keygen.md. After a real key generation proofs/resets-graupel.md gives no count at a
release under copies. No claim says that the test in the clear has streams to range over on a changed table. The choice
and the change count as moves. With all advantages at zero, ε = 2 ^ (-130.91) and 2 ^ 64 moves, the bound is
2 ^ (-125.8) at 2 ^ 128 oracle calls, where that file has 2 ^ (-127.7). At 2 ^ 84 calls it is 2 ^ (-130.8), and
2 ^ (-129.8) in the clear (computed). Section 8 of proofs/graupel.md takes each rounding of Γ in its Theorem 3(b), and the dealer here has width 2 and the cut 27.

After the dealer the premise on the evaluator is that of Tamper.Game. After the ideal key generation it is that of
IdealKeygen.Game, and the two problems on the table have errors of width 3.2. The reductions to the PRF, to the hash and
to these two problems then draw from the sampler that the adversary names, so their terms have content only where the
sampler is code. All reductions read the centre of Γ that it names, a vector of reals.

The second claim is not Lemma 0 of proofs/graupel-keygen.md, and it does not give the term that Theorem 2 of proofs/resets-graupel.md takes from it. That lemma
names shares whole, which Whole covers and this file covers at
#C = T - 1 alone. It also takes ρ and the seed of the table from one coin and puts random functions in place of the PRF,
and Lemma B of proofs/resets-graupel.md, the step to copies, allows several records of one party. None of these three has a claim here.

The claims are in the random oracle model, for classical adversaries and static corruption. A forgery counts only if the
changed table has short errors, and an evaluator that passes no block meets each premise. Honest processes go on signing on
a table that fails the test. With changed shares a lock need not open for a coordinator that does not know the change,
and the message can then count as signed all the same. The other limits are those of Resets.Statement.Claim,
Tamper.Release.Claim and Release.Clear. A dealer on seeds, several records of one party, resharing and the protocol of key
generation are not covered. -/
noncomputable section
namespace Graupel.Resets.After
export Graupel.Adaptive.After (Caller Drift toSign advGenerator advLock advForgery)
open Classical Finset Function Common Graupel.Falls
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary S E)

/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central : Caller S := (toSign S E T).run ((imitate S F T N C).run ((front S F T N C).run A))
/-- The rule that the reductions read: the opening, or the release under the opening key. -/
def rule (rel : Bool) : Rule E := if rel then passed F C Opens else opened F C
/-- The advantage against the PRF, and the chance that the reduction finds a collision of the hash. -/
def advPrf (rel : Bool) : ℝ := advantage (prf F) ((toPrf S F T N C (rule F C rel)).run A ())
def advCollision : ℝ := collision F ((toCollision S F T N C).run A ())
/-- Marks the calls of oracles. -/
abbrev isOracle : Call S → Bool := onBelow (onBelow Move.isOracle)
/-- A makes at most qH oracle calls and at most M other moves. -/
def Bounded (qH M : ℕ) : Prop := ∀ x, Law.Calls isOracle (A x) qH ∧ Law.Calls (!isOracle ·) (A x) M
variable (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The bound for the count that rel chooses, where table gives the two terms on the table. -/
def limit (rel : Bool) (ε : ℝ) (qH M : ℕ) : ℝ := let B := central F T N C A
  bound (calls qH M) ε (advPrf F T N C A rel + advCollision F T N C A) (table rel B + advGenerator rel D B + advLock rel D B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)
/-- The five counts, under the premise Correct on the evaluator. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) ε qH M,
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded A qH M →
  forge S F T N C (opened F C) A ≤ limit F T N C A D table false ε qH M ∧
  forge S F T N C (answered F C) A ≤ limit F T N C A D table true ε qH M ∧
  forge S F T N C (passed F C Answered) A ≤ limit F T N C A D table true ε qH M ∧
  forge S F T N C (passed F C Opens) A ≤ limit F T N C A D table true ε qH M ∧
  forge S F T N C (passed F C Clear) A ≤ limit F T N C A D table true (2 * ε) qH M
/-- The bounds after a dealer whose output is altered. -/
def Altered : Prop := Bounds Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct
/-- The bounds after the ideal key generation. -/
def AfterIdeal : Prop := Bounds Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Resets.After
