import Graupel.Flat.Statement.Claim
import Graupel.KeySeed.Statement
/-! # Flat Graupel with a dealer that expands the signing key from a seed

The game starts from the dealer's keys in the sense of Graupel.KeySeed, so a dealer that expands ρ and the signing key
from seeds of 32 bytes costs the loss that is priced there. The limits of that file apply: two further random oracles
stand for the expansion, and the reference dealer's other seeds and samplers are not covered. At 2 ^ 128 calls on seeds the
loss leads. With 128 seeds, all advantages at 0 and the base circuit's figure for ε, the bound then lies between
2 ^ (-128) and 2 ^ (-127.3) (computed). -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
open Graupel.KeySeed (Keyed Searcher ofModel unseeded loss)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The three oracles that the base's dealer calls. It calls no other, and a draw stands for them here. -/
def dealerCalls : (z : Graupel.Oracle) → Prog Oracle Oracle.Ans z.Ans
  | .expandA ρ => call (Sum.inl (Sum.inr (Fixed.expandA ρ)))
  | .halvesSk seed => call (Sum.inl (Sum.inr (Fixed.halvesSk seed)))
  | .halvesOk seed => call (Sum.inl (Sum.inr (Fixed.halvesOk seed)))
  | z => sample z.dist
/-- The rest of the dealer, from the keys on. -/
def dealFrom (κ : Keys) : Prog Oracle Oracle.Ans (Table × (Party → State E) × Keys) := do
  let table ← expand (fun z => call (Sum.inl (Sum.inr z))) F.name κ.table.toPublished
  let z ← sample (zeroShares T); let K ← sample (unif (Party × Party → Key))
  pure (table, dealt F T N table (fun i => ringElement κ.ok + z i) K, κ)
/-- The game with the goal win, from the keys on. -/
def keyedGame (win : Goal (scheme F T N) (Forgery types)) :=
  ofModel (model F T N) Oracle.dist dealerCalls (dealFrom F T N) C win
/-- For each goal, at most D seeds add the loss to the chance with direct draws. So each bound on forge, that of AsWritten
among them, holds with seeds for the adversary B, plus the loss, and so do the counts of PublicCounts. The last part
writes this out for Unforgeable. qS counts the calls of the two oracles of the expansion. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Searcher _ _ _) (qS D : ℕ),
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B := unseeded A
  (∀ win, let p := (model F T N).adv (.random Oracle.dist) C win B
    (keyedGame F T N C win).chance B = p ∧ (keyedGame F T N C win).seeded D A ≤ p + loss qS D) ∧
  ∀ ε (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N B qH M →
    (keyedGame F T N C (goal F T N)).seeded D A ≤ bound (calls qH M) ε (advPrf F T N C B + advCollision F T N C B)
      (machinery F T N C B) (2 ^ (1.21 : ℝ) * advForgery F T N C B) + loss qS D
end Graupel.Flat
