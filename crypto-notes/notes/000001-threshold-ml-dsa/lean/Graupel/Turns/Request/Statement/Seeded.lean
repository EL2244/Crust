import Graupel.KeySeed.Statement
import Graupel.Turns.Request.Statement.Release
/-! # Graupel on request: the count at a pass, with a dealer that expands the signing key from a seed

The games at a pass start from the dealer's keys, so the transfer of Graupel/KeySeed/Statement applies to them, with the model
of the expansion and the limits that are named there. At 2 ^ 128 calls and 128 seeds the added term is at most 2 ^ (-127.5)
(KeySeed.Figure). With as many calls of the game's oracles, 2 ^ 64 messages, ε = 2 ^ (-130.91) and all advantages at zero, both
bounds are then under 2 ^ (-125.4) (2 ^ (-125.48) on ciphertexts and 2 ^ (-125.44) in the clear, computed by code/calc/graupel/lean_bounds.py), where section 3
of proofs/graupel.md has 2 ^ (-126.8) for the seeded key. Turns/Request/Carried/Statement has the quantum form (QuantumSeeded). -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold
open KeySeed (Searcher unseeded loss)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The game at a pass, from the keys on. -/
def keyed : KeySeed.Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E × Store))) (Forgery types) where
  σ := Config (scheme F T N) × List Release.Entry
  ν := Oracle.dist
  up := call
  start := dealing F T N C
  answer := noting F T N (entries F T N)
  win f s := Release.goal F T N s.2 f (seen F T N s.1)
/-- The same with v and b read in the clear. The state keeps the keys. -/
def keyedClear : KeySeed.Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E × Store))) (Forgery types) where
  σ := Keys × Config (scheme F T N) × List Release.Entry
  ν := Oracle.dist
  up := call
  start κ := (fun y => (y.1, κ, y.2)) <$> dealing F T N C κ
  answer x s := (fun r => (r.1, s.1, r.2)) <$> noting F T N (clearEntries F T N s.1) x s.2
  win f s := Release.goal F T N s.2.2 f (seen F T N s.2.1)
/-- These are the games of AtPass and InClear. With at most D seeds and qS calls of the two oracles of the expansion, their
classical bounds hold with the added term. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B := unseeded A; let A' := relay F T N B
  let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A') + loss qS D
  (keyed F T N C).chance B = forgePass F T N C B ∧ (keyedClear F T N C).chance B = forgeClear F T N C B ∧
  (keyed F T N C).seeded D A ≤ limit ε ∧ (keyedClear F T N C).seeded D A ≤ limit (2 * ε)
/-- The same bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def SeededWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let A' := relay F T N (unseeded A)
  let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.advOpening F T N C A' + Release.advCircular F T N C A' + x ((Release.Solver.generator F T N C).run A' ()) +
      Release.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run A')) + loss qS D
  (keyed F T N C).seeded D A ≤ limit ε ∧ (keyedClear F T N C).seeded D A ≤ limit (2 * ε)
/-- The classical choices of Release.FromStandard, with its limits. -/
def SeededFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, SeededWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → SeededWith x (advStock passes pre S)
end Graupel.OnRequest
