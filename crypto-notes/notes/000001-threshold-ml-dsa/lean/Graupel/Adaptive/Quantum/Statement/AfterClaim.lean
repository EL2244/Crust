import Graupel.Adaptive.Keys.Statement.Claim
import Graupel.Adaptive.Keys.Statement.Clear
import Graupel.Adaptive.Quantum.Statement.AfterLayers
import Graupel.Adaptive.Quantum.Statement.Claim
/-! # Adaptive corruption with calls in superposition: after an altered dealer, and in the clear

The games, the five counts, the premises on the evaluator and their limits are those of Adaptive.Keys.Statement.Claim and
Adaptive.Keys.Statement.Clear. The adversary and the bound are those of Claim in this folder. The choice and the change are
classical, and they count as moves. The counts in the clear cost ε once more, and no claim gives them at one ε. With the
figures of Claim they are 2 ^ (-129.8) at depth 2 ^ 40 and 2 ^ (-121.3) at depth 2 ^ 64 (computed).

The claim in three stages is the part of Theorem 1 of proofs/adaptive-quantum-graupel.md on tampering. The definitions take
any source of keys, the claim here is for the dealer, and Ideal.Statement has the ideal key generation. Not covered: the game
with hidden keys of Adaptive.Keys.Hidden, so no claim gives the step that Theorem 2 of that file uses. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Tamper.Release (Answered Opens Clear)
/-- With a dealer whose output is not altered, the bound at a release holds at 2 ε for the record in the clear. -/
def QuantumInClear : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forgeClear F T N B.shadow ≤ Steady.limit F T N B.shadow true (2 * ε) q d h M
namespace After
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- A quantum program in the interface of the game in three stages. Its choice and its change are classical. -/
abbrev QuantumAdversary := Quantum.Attacker (Given E) (Call S F T N) (Reply S F T N) (Forgery types)
namespace Steady
variable {S} (A : Adversary S F T N)
/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central : Caller S := (toSign S E T).run ((imitate S F T N).run ((front S F T N).run A))
variable (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The bound for the count that rel chooses, where table gives the two terms on the table. -/
def limit (rel : Bool) (ε : ℝ) (q d h M : ℕ) : ℝ := let B := central F T N A
  Adaptive.Steady.bound (d * q + calls (q + h) M) ε (advCollision F T N A) (table rel B + advGenerator rel D B + advLock rel D B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)
/-- The five counts, under the premise Correct on the evaluator, for q calls in superposition in d layers, h classical oracle
calls and M other moves. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N (B : QuantumAdversary S F T N) ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary S F T N := B.shadow
  forge S F T N .opened A ≤ limit F T N A D table false ε q d h M ∧ forge S F T N .answered A ≤ limit F T N A D table true ε q d h M ∧
  forgeBy S F T N Answered A ≤ limit F T N A D table true ε q d h M ∧ forgeBy S F T N Opens A ≤ limit F T N A D table true ε q d h M ∧
  forgeBy S F T N Clear A ≤ limit F T N A D table true (2 * ε) q d h M
end Steady
/-- The bounds after a dealer whose output is altered. -/
def QuantumAltered : Prop := Steady.Bounds dealt Dealt.table Tamper.Correct
end After
end Graupel.Adaptive
