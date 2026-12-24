import Graupel.Heeded.Statement.Claim
import Graupel.Statement.Release.Clear
import Graupel.Statement.Release.Corollaries
import Graupel.Statement.Strong.Release.Clear
import Graupel.Statement.Strong.Release.List
/-! # Graupel at a true release, when a refused command to reshare counts for nothing

The games of Release/Game, Release/Clear, Strong/Release/Game and Strong/Release/Clear, all with one committee, keep a
record beside the log, which no step reads and the adversary does not see. Here their goals are read on the same record
and on the log without refused commands to reshare. A refused command adds no entry, so the sieve of Claim plays these
games exactly too. The bounds below hold with the same terms and counts at the adversary behind it. Claim says what the
sieve costs, which bounds are not restated and which games are not covered. -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- A forgery on a message that was not released. -/
def forgeRelease (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr
  (Release.play F T N C A >>= fun r => (Release.goal F T N r.2.2).heeded Output.refused r.1 r.2.1)
/-- The same, with the value and the bit of the rejection test read in the clear. This is Release.forgeClear written out,
with the stricter goal in its last line. -/
def forgeClear (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  let r ← (A (κ.table, fun i => if i ∈ C then some (state i) else none)).serve (Release.clearAnswer F T N κ)
    (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  (Release.goal F T N r.2.2).heeded Output.refused r.1 r.2.1
/-- A goal that reads the record with commitment hashes. -/
def successMarked (win : List Release.Marks.Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr (Release.Marks.play F T N C A >>= fun r => (win r.2.2).heeded Output.refused r.1 r.2.1)
/-- The same in the clear. This is Release.Marks.successClear written out, with the stricter goal in its last line. -/
def successClear (win : List Release.Marks.Mark → Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  let r ← (A (κ.table, fun i => if i ∈ C then some (state i) else none)).serve
    (Release.Marks.answer F T N (Release.clearEntries F T N κ)) (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  (win r.2.2).heeded Output.refused r.1 r.2.1

/-- Each stricter chance is the chance behind the sieve. Without its record, each play and each answer in the clear is
that of Graupel's game, so the clause of NoLoss on protected keys and lines holds in these games too. -/
def ReleaseTransfers : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (∀ A, forgeRelease F T N C A = Release.forge F T N C (behind F T N C A) ∧
    forgeClear F T N C A = Release.forgeClear F T N C (behind F T N C A)) ∧
  (∀ α win (A : Threshold.Adversary (scheme F T N) α),
    successMarked F T N C win A = Release.Marks.success F T N win C (behind F T N C A) ∧
    successClear F T N C win A = Release.Marks.successClear F T N win C (behind F T N C A)) ∧
  (∀ α (A : Threshold.Adversary (scheme F T N) α),
    (fun r => (r.1, r.2.1)) <$> Release.play F T N C A = (model F T N).play C A ∧
    (fun r => (r.1, r.2.1)) <$> Release.Marks.play F T N C A = (model F T N).play C A) ∧
  ∀ κ x, (∀ g, (fun r => (r.1, r.2.1)) <$> Release.clearAnswer F T N κ x g = (model F T N).answer x g.1) ∧
    ∀ g, (fun r => (r.1, r.2.1)) <$> Release.Marks.answer F T N (Release.clearEntries F T N κ) x g = (model F T N).answer x g.1
open Release.Marks in
/-- Each stricter chance is at least the chance in the game as it stands. -/
def Stricter : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (∀ A, Graupel.forgeMore F T N C A ≤ Heeded.forgeMore F T N C A) ∧
  (∀ A, Graupel.forgeStrong F T N C A ≤ Heeded.forgeStrong F T N C A) ∧
  (∀ A, Release.forge F T N C A ≤ forgeRelease F T N C A ∧ Release.forgeClear F T N C A ≤ forgeClear F T N C A) ∧
  (∀ win ∈ [moreGoal F T N, listGoal F T N, pointGoal F T N], ∀ A, Release.Marks.success F T N win C A ≤ successMarked F T N C win A ∧
    Release.Marks.successClear F T N win C A ≤ Heeded.successClear F T N C win A) ∧
  ∀ A, Release.Marks.forgeStrong F T N C A ≤ successMarked F T N C (strongGoal F T N) A ∧
    Release.Marks.successClear F T N (strongGoal F T N) C A ≤ Heeded.successClear F T N C (strongGoal F T N) A
/-- The bound of Graupel.UnforgeableAtRelease. -/
def UnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  let A' := behind F T N C A
  forgeRelease F T N C A ≤ bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
/-- The bound of Graupel.QuantumUnforgeableAtRelease. -/
def QuantumUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A' : Adversary F T N := (quantumBehind F T N C B).shadow
  forgeRelease F T N C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
/-- The bounds of Graupel.Release.ClearBounds. -/
def UnforgeableInClear : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ A qH, Bounded F T N A qH M → let A' := behind F T N C A
    forgeClear F T N C A ≤ bound (calls qH M) (2 * ε) (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')) ∧
  ∀ (B : QuantumAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A' : Adversary F T N := (quantumBehind F T N C B).shadow
    forgeClear F T N C B.shadow ≤ quantumBound (d * q + calls (q + h) M) (2 * ε)
      (Release.advPrf F T N C A' + advCollision F T N C A') (Release.machinery F T N C A')
      (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
/-- The bound of Graupel.OneMoreUnforgeableAtRelease. -/
def OneMoreAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A₀ := behind F T N C A; let A' := OneMore.packed F T N n A₀
  successMarked F T N C (Release.Marks.moreGoal F T N) A ≤ OneMore.advMsis F T N C n A₀ + bound (calls (qH + 7 * n) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (Release.Marks.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The bound of Graupel.QuantumOneMoreUnforgeableAtRelease. -/
def QuantumOneMoreAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A₀ : ManyAdversary F T N := (quantumBehind F T N C B).shadow; let A' := OneMore.packed F T N n A₀
  successMarked F T N C (Release.Marks.moreGoal F T N) B.shadow ≤ OneMore.advMsis F T N C n A₀ +
    quantumBound (d * q + calls (q + (h + 7 * n)) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (Release.Marks.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The bound of Graupel.StronglyUnforgeableAtRelease. -/
def StrongAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : StrongAdversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A₀ := behind F T N C A; let A' := OneMore.packed F T N 1 (Release.Marks.single F T N A₀); let n := calls (qH + 7) M
  successMarked F T N C (Release.Marks.strongGoal F T N) A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) +
    n ^ 2 / 2 ^ 387 + bound n ε (Release.Marks.advPrf F T N C A' + advCollision F T N C A')
    (Release.Marks.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The bound of Graupel.QuantumStronglyUnforgeableAtRelease. -/
def QuantumStrongAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumStrongAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A₀ : StrongAdversary F T N := (quantumBehind F T N C B).shadow
  let A' := OneMore.packed F T N 1 (Release.Marks.single F T N A₀); let n := calls (q + (h + 7)) M; let D := d * q + n
  successMarked F T N C (Release.Marks.strongGoal F T N) B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) +
    D * n / 2 ^ 379 + quantumBound D ε (Release.Marks.advPrf F T N C A' + advCollision F T N C A')
    (Release.Marks.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The classical bound of Graupel.Release.UnforgeableWith. -/
def ReleaseWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M → let A' := behind F T N C A
  forgeRelease F T N C A ≤ bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.advOpening F T N C A' + Release.advCircular F T N C A' + x ((Release.Solver.generator F T N C).run A' ()) +
      Release.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run A'))
/-- The quantum bound of Graupel.Release.QuantumUnforgeableWith. -/
def QuantumReleaseWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A' : Adversary F T N := (quantumBehind F T N C B).shadow
  forgeRelease F T N C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
    (Release.advOpening F T N C A' + Release.advCircular F T N C A' + x ((Release.Solver.generator F T N C).run A' ()) +
      Release.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run A'))
/-- The choices of Graupel.Release.FromStandard. -/
def ReleaseFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, ReleaseWith x y ∧ QuantumReleaseWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → ReleaseWith x (advStock passes pre S)

/-! ## Lists, points and the forms in the clear -/
open Release.Marks
open Graupel.OneMore (packed advMsis)
/-- The premises that these bounds share, for a classical adversary that lists at most n signatures. -/
def ForLists (p : ∀ {E : Evaluator} (F : Primitives E) (T N : ℕ), Finset Party → ℝ → ManyAdversary F T N → (qH M n : ℕ) → Prop) :
    Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : ManyAdversary F T N) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  p F T N C ε A qH M n
/-- The same for a quantum adversary. -/
def ForQuantumLists (p : ∀ {E : Evaluator} (F : Primitives E) (T N : ℕ), Finset Party → ℝ → QuantumManyAdversary F T N →
    (q d h M n : ℕ) → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  p F T N C ε B q d h M n
/-- The bounds of Graupel.ListUnforgeableAtRelease and its quantum form. -/
def ByLists : Prop := (ForLists fun F T N C ε A qH M n => let A₀ := behind F T N C A
    successMarked F T N C (listGoal F T N) A ≤ advMsis F T N C n A₀ +
      terms F T N (bound (calls (qH + 7 * n) M) ε) C (packed F T N n A₀)) ∧
  ForQuantumLists fun F T N C ε B q d h M n => let A₀ : ManyAdversary F T N := (quantumBehind F T N C B).shadow
    successMarked F T N C (listGoal F T N) B.shadow ≤ advMsis F T N C n A₀ +
      terms F T N (quantumBound (d * q + calls (q + (h + 7 * n)) M) ε) C (packed F T N n A₀)
/-- The bounds of Graupel.UnforgeableByPoints and its quantum form at ε, and those in the clear at 2 ε. -/
def ByPoints : Prop := (ForLists fun F T N C ε A qH M n => let A₁ := sifted F T N n (behind F T N C A)
    let limit (ε : ℝ) := advMsis F T N C n A₁ + terms F T N (bound (calls (qH + 11 * n) M) ε) C (packed F T N n A₁)
    successMarked F T N C (pointGoal F T N) A ≤ limit ε ∧ Heeded.successClear F T N C (pointGoal F T N) A ≤ limit (2 * ε)) ∧
  ForQuantumLists fun F T N C ε B q d h M n => let A₁ := sifted F T N n (quantumBehind F T N C B).shadow
    let limit (ε : ℝ) := advMsis F T N C n A₁ + terms F T N (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε) C (packed F T N n A₁)
    successMarked F T N C (pointGoal F T N) B.shadow ≤ limit ε ∧
      Heeded.successClear F T N C (pointGoal F T N) B.shadow ≤ limit (2 * ε)
/-- The one-more bounds of Graupel.Release.Marks.ClearBounds. -/
def OneMoreInClear : Prop := (ForLists fun F T N C ε A qH M n => let A₀ := behind F T N C A
    Heeded.successClear F T N C (moreGoal F T N) A ≤ advMsis F T N C n A₀ +
      terms F T N (bound (calls (qH + 7 * n) M) (2 * ε)) C (packed F T N n A₀)) ∧
  ForQuantumLists fun F T N C ε B q d h M n => let A₀ : ManyAdversary F T N := (quantumBehind F T N C B).shadow
    Heeded.successClear F T N C (moreGoal F T N) B.shadow ≤ advMsis F T N C n A₀ +
      terms F T N (quantumBound (d * q + calls (q + (h + 7 * n)) M) (2 * ε)) C (packed F T N n A₀)
/-- The strong bounds of Graupel.Release.Marks.ClearBounds. -/
def StrongInClear : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : StrongAdversary F T N) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    let A₀ := behind F T N C A; let n := calls (qH + 7) M
    Heeded.successClear F T N C (strongGoal F T N) A ≤ advMsis F T N C 2 (Marked.both F T N A₀) + n ^ 2 / 2 ^ 387 +
      terms F T N (bound n (2 * ε)) C (packed F T N 1 (single F T N A₀))) ∧
  ∀ (B : QuantumStrongAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A₀ : StrongAdversary F T N := (quantumBehind F T N C B).shadow; let n := calls (q + (h + 7)) M; let D := d * q + n
    Heeded.successClear F T N C (strongGoal F T N) B.shadow ≤ advMsis F T N C 2 (Marked.both F T N A₀) + D * n / 2 ^ 379 +
      terms F T N (quantumBound D (2 * ε)) C (packed F T N 1 (single F T N A₀))
end Graupel.Heeded
