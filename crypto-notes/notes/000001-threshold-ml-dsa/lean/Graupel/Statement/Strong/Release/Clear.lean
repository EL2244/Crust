import Graupel.Statement.Release.Clear
import Graupel.Statement.Strong.Release.Points
/-! # Graupel: the strong and one-more games at a true release, with v and b read in the clear

The games of this folder read the value v and the bit b from the parties' ciphertexts. The games here read the rejection
test itself, on the dealer's keys, as proofs/graupel-strong.md does and as Release.Clear does for plain forgery. The step
between them costs ε once more, so six bounds hold at 2 ε, and at ε = 2 ^ (-130.91) the floor is near 2 ^ (-129.9).
These are the one-more and strong bounds and the bounds by points. No claim gives these counts at one ε. The test, and
what it leaves open on wrong keys, are those of Release.Clear. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-- The game from the dealer's keys on, where new gives the entries of a move. -/
def fromKeys (new : Config (scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Entry)
    (win : List Mark → Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) (κ : Keys) :
    Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  let r ← (A (κ.table, fun i => if i ∈ C then some (state i) else none)).serve (answer F T N new)
    (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  win r.2.2 r.1 r.2.1
/-- The chance that A reaches the goal when the record holds the attempts that are released in the clear. -/
def successClear (win : List Mark → Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr (keyGen >>= fun κ => fromKeys F T N (clearEntries F T N κ) win C A κ)
/-- With the entries of Release.Game this is the game of this folder. With the test in the clear, the chance moves by ε at
most. Both hold for each goal, strongGoal and moreGoal among them, and for each adversary, the shadow of a quantum one
among them. -/
def InClear : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (α : Type) (win : List Mark → Goal (scheme F T N) α) A,
  success F T N win C A = (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N (entries F T N) win C A) ∧
  ∀ ε, 0 < T → 0 ≤ ε → E.Correct ε → |successClear F T N win C A - success F T N win C A| ≤ ε
/-- The terms of the bounds for A', under a bound f. -/
def terms (f : ℝ → ℝ → ℝ → ℝ) (C : Finset Party) (A' : Adversary F T N) : ℝ :=
  f (advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A') (2 ^ (1.21 : ℝ) * advForgery F T N C A')
open Graupel.OneMore (packed advMsis) in
/-- The six bounds at this count. -/
def ClearBounds : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : ManyAdversary F T N) qH n,
    (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
    successClear F T N (moreGoal F T N) C A ≤ advMsis F T N C n A +
      terms F T N (bound (calls (qH + 7 * n) M) (2 * ε)) C (packed F T N n A)) ∧
  (∀ (B : QuantumManyAdversary F T N) q d h n, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    let A : ManyAdversary F T N := B.shadow
    successClear F T N (moreGoal F T N) C A ≤ advMsis F T N C n A +
      terms F T N (quantumBound (d * q + calls (q + (h + 7 * n)) M) (2 * ε)) C (packed F T N n A)) ∧
  (∀ (A : StrongAdversary F T N) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let n := calls (qH + 7) M
    successClear F T N (strongGoal F T N) C A ≤ advMsis F T N C 2 (Marked.both F T N A) + n ^ 2 / 2 ^ 387 +
      terms F T N (bound n (2 * ε)) C (packed F T N 1 (single F T N A))) ∧
  (∀ (B : QuantumStrongAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : StrongAdversary F T N := B.shadow; let n := calls (q + (h + 7)) M; let D := d * q + n
    successClear F T N (strongGoal F T N) C A ≤ advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 +
      terms F T N (quantumBound D (2 * ε)) C (packed F T N 1 (single F T N A))) ∧
  (∀ (A : ManyAdversary F T N) qH n,
    (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
    successClear F T N (pointGoal F T N) C A ≤ advMsis F T N C n (sifted F T N n A) +
      terms F T N (bound (calls (qH + 11 * n) M) (2 * ε)) C (packed F T N n (sifted F T N n A))) ∧
  ∀ (B : QuantumManyAdversary F T N) q d h n, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    let A : ManyAdversary F T N := B.shadow
    successClear F T N (pointGoal F T N) C A ≤ advMsis F T N C n (sifted F T N n A) +
      terms F T N (quantumBound (d * q + calls (q + (h + 11 * n)) M) (2 * ε)) C (packed F T N n (sifted F T N n A))
end Graupel.Release.Marks
