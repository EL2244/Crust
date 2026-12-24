import Graupel.KeySeed.Statement
import Graupel.Turns.Crew.Statement.Pass.OnRequest
/-! # Graupel by turns: the count at a pass with v and b in the clear, and with a dealer that expands the key from a seed

The game of Pass/Game reads the value v and the bit b of the rejection test from
the members' ciphertexts, which agree with the test on keys for which the evaluator is right. The games here start from the
dealer's keys and take the test as a parameter. The step to the test in the clear costs ε once more, so the bound holds at
2 ε. No claim gives this count at one ε. The test in the clear asks all streams that give the block, and not those of the oracle alone. Some streams give each
block that a member holds (Decrypts). By reading, the oracle's streams are
among them on each key, so this count is at least as late as a count on the oracle's streams. The test is no efficient program, and no
reduction runs it.

The transfer of Graupel/KeySeed/Statement applies to these games, with the model of the expansion and the limits that are
named there. At 2 ^ 128 calls and 128 seeds the added term is at most 2 ^ (-127.5) (KeySeed.Figure). All claims here are
classical, with the terms, premises and limits of Pass/Claim. -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry Opens dealt)
open Graupel.Turns.Crew.Held (rule)
open KeySeed (Keyed Searcher unseeded loss)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (test : Keys → Test E)

/-- The test on ciphertexts. -/
def onCiphertexts : Keys → Test E := fun _ => Opens
/-- The test in the clear: on all streams that give the block, v' is the value of the rejection test and its bit accepts. -/
def inClear : Keys → Test E := fun κ _ _ _ => Release.Clear κ
/-- The states that the dealer gives, from its keys. -/
def states (κ : Keys) : Prog Oracle Oracle.Ans (Party → State E) := do
  let a ← sample (unif (Fin Z.f → RQ)); let K ← sample (unif (Party × Party → Key))
  pure fun i => ⟨dealt F.toPrimitives (Z.f + 1) Z.N κ a K i, fun _ => .idle, fun _ => none⟩
/-- The whole form, from the keys on. The state keeps the keys. -/
def keyed : Keyed Oracle.Ans (Move.Reply (S := scheme F Z)) (Given E) (Forgery types) where
  σ := Keys × Config (scheme F Z) × List Entry
  ν := Oracle.dist
  up z := call (Sum.inl z)
  start κ := (fun s => ((κ.table, fun i => if i ∈ C then some (s i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩, [])) <$>
    states F Z κ
  answer x g := (fun r => (r.1, g.1, r.2, meeting F Z (test g.1) g.2.1.state x r.1 ++ g.2.2)) <$> (model F Z).answer x g.2.1
  win f g := goal F Z g.2.2 f g.2.1
/-- The form on request, from the keys on. -/
def heldKeyed : Keyed Oracle.Ans (Move.Reply (S := (rule F Z).scheme)) (Table × (Party → Option (rule F Z).scheme.State))
    (Forgery types) where
  σ := Keys × Config (rule F Z).scheme × List Entry
  ν := Oracle.dist
  up z := call (Sum.inl z)
  start κ := (fun s => ((κ.table, fun i => if i ∈ C then some (s i, (rule F Z).empty) else none), κ,
    ⟨⟨κ.table, C.toList.map .corrupt⟩, fun i => (s i, (rule F Z).empty), ()⟩, [])) <$> states F Z κ
  answer x g := (fun r => (r.1, g.1, r.2)) <$> heldAnswer F Z (test g.1) x g.2
  win f g := (rule F Z).goal (goal F Z g.2.2) f g.2.1
/-- With the test on ciphertexts these are the games of Pass/Game and Pass/OnRequest. At each test the relay has the chance
of the adversary on request. With the test in the clear, the chance moves by ε at most. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C,
  (∀ A, (keyed F Z C onCiphertexts).chance A = forge F Z C A) ∧ (∀ A, (heldKeyed F Z C onCiphertexts).chance A = forgeHeld F Z C A) ∧
  (∀ test A, (heldKeyed F Z C test).chance A = (keyed F Z C test).chance (Held.relay F Z A)) ∧
  ∀ A ε, 0 ≤ ε → E.Correct ε → |(keyed F Z C inClear).chance A - forge F Z C A| ≤ ε
/-- A bound lim holds at ε on ciphertexts and at 2 ε in the clear, in both forms. It holds for the dealer with direct draws,
and with the added term for a dealer with at most D seeds and qS calls of the two oracles of the expansion. -/
def Under (lim : ∀ {E : Evaluator} (F : Primitives E) Z, Finset Party → ℝ → Adversary F Z (Forgery types) → ℕ → ℕ → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ) (qH qS M D : ℕ),
  Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε →
  ∀ test ε', test = onCiphertexts ∧ ε' = ε ∨ test = inClear ∧ ε' = 2 * ε →
  (∀ A, Bounded F Z A qH M → (keyed F Z C test).chance A ≤ lim F Z C ε' A qH M) ∧
  (∀ A, Held.Bounded F Z A qH M → (heldKeyed F Z C test).chance A ≤ lim F Z C ε' (Held.relay F Z A) qH M) ∧
  (∀ A : Searcher _ _ _, Bounded F Z (unseeded A) qH M → (∀ i, Law.Calls Sum.isRight (A i) qS) →
    (keyed F Z C test).seeded D A ≤ lim F Z C ε' (unseeded A) qH M + loss qS D) ∧
  ∀ A : Searcher _ _ _, Held.Bounded F Z (unseeded A) qH M → (∀ i, Law.Calls Sum.isRight (A i) qS) →
    (heldKeyed F Z C test).seeded D A ≤ lim F Z C ε' (Held.relay F Z (unseeded A)) qH M + loss qS D
/-- This is so for the bound of Pass/Claim. -/
def Dealers : Prop := Under limit
end Graupel.Turns.Crew.Pass
