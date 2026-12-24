import Graupel.KeySeed.Statement
import Graupel.Turns.Whole.Statement.Pass.Clear
/-! # Graupel with tokens: the count at a pass, with a dealer that expands the signing key from a seed

The game at a pass starts from the dealer's keys, so the transfer of Graupel/KeySeed/Statement applies to it, with the model
of the expansion and the limits that are named there. The claims here are classical. The first reads v and b from
ciphertexts. The second reads them in the clear, and by reading its count is at least as late as a count on the oracle's streams (see Pass/Clear). Both take the
dealer with seeds in a model with two further oracles apart from H, and no claim
takes the step to a forger with one function H.

Take 2 ^ 128 calls of each kind, up to 2 ^ 128 messages, 128 seeds, ε = 2 ^ (-130.91) and all advantages at zero. Then the
first bound is under 2 ^ (-127.37) with no approvers and under 2 ^ (-126.65) with them, and the second is under
2 ^ (-127.25) and 2 ^ (-126.58). These figures are computed, with no claim. The added term leads. It divides by the rate of the key test, which is proved to be 3 / 4 or more. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
open KeySeed (Searcher unseeded loss)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The game at a pass, from the keys on. -/
def keyed : KeySeed.Keyed Oracle.Ans (Move.Reply (S := scheme F Z)) (Table × (Party → Option (State E))) (Forgery types) where
  σ := Config (scheme F Z) × List Entry
  ν := Oracle.dist
  up z := call (Sum.inl z)
  start κ := do
    let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key)); let b ← sample (unif (Fin Z.f → Vec 5 Fq))
    let state := dealt F Z κ a K b
    pure ((κ.table, fun i => if i ∈ C then some (state i) else none), ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  answer := answer F Z
  win f s := goal F Z s.2 f s.1
/-- The same with v and b read in the clear. The state keeps the keys. -/
def keyedClear : KeySeed.Keyed Oracle.Ans (Move.Reply (S := scheme F Z)) (Table × (Party → Option (State E))) (Forgery types) where
  σ := Keys × Config (scheme F Z) × List Entry
  ν := Oracle.dist
  up z := call (Sum.inl z)
  start κ := (fun y => (y.1, κ, y.2)) <$> (keyed F Z C).start κ
  answer x s := (fun r => (r.1, s.1, r.2)) <$> clearAnswer F Z s.1 x s.2
  win f s := goal F Z s.2.2 f s.2.1
/-- This is the game of Pass/Game. With at most D seeds and qS calls of the two oracles of the expansion, the classical
bounds of Unforgeable and MembersAlone hold with the added term. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B : Adversary F Z (Forgery types) := unseeded A
  let bound (outer : ℝ) := tokensBound (calls qH M) ε outer (machinery F Z C B) (2 ^ (1.21 : ℝ) * advForgery F Z C B) + loss qS D
  (keyed F Z C).chance B = chance F Z (goal F Z) C B ∧ (keyed F Z C).seeded D A ≤
    bound (outer F Z C B + advPairPrf F Z C (barred F Z) B + advApprovalPrf F Z C (barred F Z) B + search qH M) ∧
  (Z.approvers = false → (keyed F Z C).seeded D A ≤ bound (outer F Z C B))
/-- This is the game of Pass/Clear, and its classical bounds hold with the added term. -/
def SeededClear : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B : Adversary F Z (Forgery types) := unseeded A
  let bound (outer : ℝ) :=
    tokensBound (calls qH M) (2 * ε) outer (machinery F Z C B) (2 ^ (1.21 : ℝ) * advForgery F Z C B) + loss qS D
  (keyedClear F Z C).chance B = forgeClear F Z C B ∧ (keyedClear F Z C).seeded D A ≤
    bound (outer F Z C B + advPairPrf F Z C (barred F Z) B + advApprovalPrf F Z C (barred F Z) B + search qH M) ∧
  (Z.approvers = false → (keyedClear F Z C).seeded D A ≤ bound (outer F Z C B))
end Graupel.Turns.Whole.Pass
