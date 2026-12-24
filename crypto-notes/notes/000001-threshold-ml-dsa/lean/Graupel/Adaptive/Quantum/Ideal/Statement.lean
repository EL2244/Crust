import Graupel.Adaptive.Quantum.Witness.AfterSpec
/-! # Adaptive corruption with calls in superposition: after the ideal key generation

The game, the counts and the bound are those of Statement.AfterClaim, for the second source of Adaptive.Keys.Statement.Game.
No file in proofs states this theorem. The source draws as IdealKeygen.Game does, but the adversary adds named vectors to dealt shares
and names no share whole, as in section 6.2 of proofs/adaptive-graupel.md. The two games differ if fewer than T - 1 parties
are corrupted at the change. The keys of pairs are real. Three reductions draw from the sampler that the adversary names,
which is a classical law here that calls no oracle and is no program, so their terms have content only where it is code. The game with hidden keys of
Adaptive.Keys.Hidden has no quantum form, so no claim gives the step that Theorem 2 of proofs/adaptive-quantum-graupel.md
uses. The other limits are those of Statement.AfterClaim and Statement.AfterSolvers. -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Control
/-- The five bounds. -/
def QuantumAfterIdeal : Prop := Steady.Bounds drawn Ideal.table IdealKeygen.Correct
namespace Steady.Drawn
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)
/-- The two solvers on the table. -/
def opening := (Solver.central ideal F T N).comp (Ideal.toOpening rel)
def circular := (Solver.central ideal F T N).comp (Ideal.toCircular rel)
/-- They give the two terms on the table, their oracles have a code, and named quantum programs play them. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel,
  (∀ A : Adversary ideal F T N, Ideal.table rel (central F T N A) =
    advantage IdealKeygen.openingLwe ((opening F T N rel).run A ()) + advantage IdealKeygen.circular ((circular F T N rel).run A ())) ∧
  KeySeed.Coded (Two (fun _ : Unit => IdealKeygen.openingRows.R × IdealKeygen.openingRows.R) (opening F T N rel).V)
    (Proof.Solver.oracles fun _ => false) ∧
  KeySeed.Coded (Two (fun _ : Unit => IdealKeygen.circularRows.R × IdealKeygen.circularRows.R) (circular F T N rel).V)
    (Proof.Solver.oracles fun _ => false) ∧
  ∀ (B : QuantumAdversary ideal F T N) q d h M, Solver.Meets B q d h M →
    Solver.Row B q d h M (opening F T N rel) false 2 1 ∧ Solver.Row B q d h M (circular F T N rel) false 2 1
/-- The bounds with LWE, MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, BoundsWith x y drawn Ideal.table IdealKeygen.Correct
/-- For the thief of the classical controls all advantages in the bounds are 0. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) c d msg rel ε q l h M, Disjoint C C' → 1 ≤ T →
  #C + #C' = T → limit F T N (thief ideal F T N C C' c d msg) drawn Ideal.table rel ε q l h M = Adaptive.Steady.size q l h M ε
end Steady.Drawn
end Graupel.Adaptive.After
