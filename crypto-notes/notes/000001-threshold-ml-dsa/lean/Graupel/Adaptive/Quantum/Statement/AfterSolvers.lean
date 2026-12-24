import Graupel.Adaptive.Quantum.Statement.AfterClaim
import Graupel.Adaptive.Quantum.Statement.Solvers
/-! # After influenced keys: the reductions are quantum programs with counted calls

The claims and their limits are those of Solvers in this folder, for the reductions of AfterClaim. The work that
Adaptive.Keys.Statement.Costs lists lies outside the counts too. The parts that range over all sources hold for the ideal key
generation as well, where the solver for collisions draws from the sampler that the adversary names, which is a law here and no
program. -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} (D : Drift S) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)
namespace Solver
variable (S) in
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front S F T N).comp (imitate S F T N)).comp (toSign S E T)
def tableless := (central S F T N).comp (toCore D)
def freshBlocks := (tableless D F T N).comp (toInner D)
/-- The solvers of the generator and for lock secret m, and the key-only forger. -/
def generator := (tableless D F T N).comp (toBlocks rel D)
def lock (m : Fin 5) := ((freshBlocks D F T N).comp (toLock rel D)).comp (Centre.reduction (Sign.setup caps engine) m)
def forger := ((freshBlocks D F T N).comp (toStatic D)).comp (toForger rel D)
set_option exponentiation.threshold 500 in
/-- The layers give the advantages that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel,
  (∀ S (D : Drift S) (A : Adversary S F T N), let B := Steady.central F T N A
    advGenerator rel D B = advantage Graupel.generator ((generator D F T N rel).run A ()) ∧
    advLock rel D B = ∑ m, advantage lockLwe ((lock D F T N rel m).run A ()) ∧
    advForgery rel D B = World.rom.nma65 true ((forger D F T N rel).run A)) ∧
  ∀ A : Adversary dealer F T N, Dealt.table rel (Steady.central F T N A) =
    advantage openingLwe (((central dealer F T N).comp (Dealt.toOpening rel)).run A ()) +
      advantage circular (((central dealer F T N).comp (Dealt.toCircular rel)).run A ())
variable {F T N} (B : QuantumAdversary S F T N) (q d h M : ℕ)
/-- A named quantum program plays the layer L, with the counts of Adaptive.Steady.Solver.Lifted. -/
def Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Reply S F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
  ∀ a, Lifts L (fun _ => o) B a k q d (Adaptive.Steady.Solver.own M + k * h) m
/-- B makes q calls in superposition in d layers, h classical oracle calls and M other moves. -/
def Meets : Prop := 1 ≤ T ∧ T ≤ N ∧ N ≤ 128 ∧ B.Caps (isOracle F T N) 1 q d h ∧ ∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M
set_option exponentiation.threshold 500 in
/-- Each reduction is such a program, at all counts. The reductions below the table are so for each source. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel q d h M,
  (∀ S (D : Drift S) (B : QuantumAdversary S F T N), Meets B q d h M →
    Row B q d h M (toCollision S F T N) false 1 0 ∧ Row B q d h M (generator D F T N rel) false 2 (2 ^ 64) ∧
    (∀ m, Row B q d h M (lock D F T N rel m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row B q d h M (forger D F T N rel) true 2 0 ∧
    (∀ a n m, (capped (served (forger D F T N rel) B) (fun _ => true) a n m).Meets (fun _ => false)
      (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
    (forger D F T N rel).Own (isOracle F T N) (onBelow fun _ => true) B.shadow (2 ^ 28 * (M + 1)) ∧
    Standard.Solved (forger D F T N rel) (generator D F T N rel) B q d (Adaptive.Steady.Solver.own M + 2 * h)) ∧
  ∀ B : QuantumAdversary dealer F T N, Meets B q d h M → Row B q d h M ((central dealer F T N).comp (Dealt.toOpening rel)) false 2 1 ∧
    Row B q d h M ((central dealer F T N).comp (Dealt.toCircular rel)) false 2 1
end Solver
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N (B : QuantumAdversary S F T N) ε q d h M, 0 ≤ ε → Correct E ε → Solver.Meets B q d h M →
  let A : Adversary S F T N := B.shadow
  let limit (rel : Bool) (ε : ℝ) := Adaptive.Steady.bound (d * q + calls (q + h) M) ε (advCollision F T N A)
    (table rel (central F T N A) + x ((Solver.generator D F T N rel).run A ()) + advLock rel D (central F T N A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F T N rel).run A))
  forge S F T N .opened A ≤ limit false ε ∧ forge S F T N .answered A ≤ limit true ε ∧ forgeBy S F T N Answered A ≤ limit true ε ∧
    forgeBy S F T N Opens A ≤ limit true ε ∧ forgeBy S F T N Clear A ≤ limit true (2 * ε)
set_option exponentiation.threshold 500 in
/-- The same for the count in the clear after a dealer whose output is not altered. -/
def ClearWith : Prop := Adaptive.Steady.Always fun _ F T N B ε q d h M => let A : Adaptive.Adversary F T N := B.shadow
  forgeClear F T N A ≤ Adaptive.Steady.bound (d * q + calls (q + h) M) (2 * ε) (Adaptive.advCollision F T N A)
    (advantage openingLwe ((Adaptive.Steady.Solver.opening F T N true).run A ()) +
      advantage circular ((Adaptive.Steady.Solver.circular F T N true).run A ()) +
      x ((Adaptive.Steady.Solver.generator F T N true).run A ()) +
      ∑ m, advantage lockLwe ((Adaptive.Steady.Solver.lock F T N true m).run A ()))
    (2 ^ (1.21 : ℝ) * y ((Adaptive.Steady.Solver.forger F T N true).run A))
/-- The generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, BoundsWith x y dealt Dealt.table Tamper.Correct ∧ ClearWith x y
end Graupel.Adaptive.After.Steady
