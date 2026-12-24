import Graupel.Statement.StandardSolvers
import Graupel.Statement.OneMore.Costs
import Graupel.Statement.Strong.Costs
/-! # Graupel: the one-more and strong bounds with terms replaced

These are the claims of `Corollaries` and `StandardSolvers` for one-more and for strong unforgeability, both counted at the
last message. The generator's term stays or gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only
forgery stays, or gives way to MLWE and SelfTargetMSIS with two calls of the hash, or, for classical adversaries, to
EUF-CMA of the stock signer. The factor `2 ^ 1.21` falls on that whole term. MSIS stands beside it as a term of its own, so no
claim here ends at strong unforgeability of the stock signer. The terms on the PRF, the hash, ring-LWE under the opening
key, circular security and the lock's problem stay, with ε. The model, the premises, the floor and the excused attempts
are those of the two claims, and `Witness/LossSpec` has figures.

The further solvers have the counts of `StandardSolvers`, with 14 n more calls for n signatures, so its figures hold here.
The file also writes MSIS as a game, so that the quantum program for the reduction to MSIS has the chance that the bounds
name. That program runs the real game with its evaluator (about 2 ^ 101 cycles at the caps). It keeps the hash as a
private oracle, and does not call the game's. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Solver (Lifts)

/-- MSIS of ML-DSA-65 for a uniform matrix, at the bounds 2 (γ₁ - β - 1) and 4 γ₂ + 2. -/
def Standard.msis : Game (Rho × Mat) Standard.Hash (Vec 5 Fq × Vec 6 Fq) := .on (fun _ : Bytes => unif Out)
  ((fun a => (a, a.2)) <$> sample (unif (Rho × Mat))) (fun x A => (·, A) <$> call x) fun (x, u) A =>
    pure (decide ((x, u) ≠ 0 ∧ A.app x + u = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred u) ≤ 1047554))
/-- The game has the advantage that `Common/Hardness` defines, and a quantum program that stands for a layer wins it with the
chance of the layer's run. The second part asks only that the game's hash has countably many answers. -/
def Standard.MsisGame : Prop := (∀ S : Rho × Mat → Common.P (Vec 5 Fq × Vec 6 Fq), World.rom.msis65 S = Standard.msis.chance S) ∧
  Solver.Hosted Standard.msis
/-- EUF-CMA of the stock signer, as in `FromStock`. -/
def advStock (passes : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Ladder.KeyOnly .rom) : ℝ :=
  World.rom.euf65 false passes (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)) + 1 / 2 ^ 199
/-- The generator's own term, or LWE in its place. -/
def generatorTerms : Set (Generator.Blocks.Teller → ℝ) := {advantage generator, advLwe}
/-- The forger's own chance, or MLWE and SelfTargetMSIS in its place. -/
def keyTerms : Set (Ladder.KeyOnly .rom → ℝ) := {World.rom.nma65 true, advLattices}

namespace OneMore
/-- The classical bound, with `x` in place of the generator's term and `y` in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : ManyAdversary F T N) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A' := packed F T N n A
  forgeMore F T N C A ≤ advMsis F T N C n A + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (advPrf F T N C A' + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + x ((Solver.generator F T N C n).run A ()) + advLock F T N C A')
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C n).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumManyAdversary F T N) (q d h M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A : ManyAdversary F T N := B.shadow; let A' := packed F T N n A
  forgeMore F T N C A ≤ advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (advPrf F T N C A' + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + x ((Solver.generator F T N C n).run A ()) + advLock F T N C A')
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C n).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the counts and the chance of the quantum program for MSIS. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (M n : ℕ), let own := 2 ^ 23 * (M + 2) + 14 * n
  (∀ (A : ManyAdversary F T N) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    Standard.Few (Solver.forger F T N C n) (Solver.generator F T N C n) A (qH + own)) ∧
  ∀ (B : QuantumManyAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (Solver.forger F T N C n) (Solver.generator F T N C n) B q d (own + 2 * h) ∧
    ∀ a, let k := 2 ^ 24 * (M + 2) + 14 * n + 1 * h
      Lifts (toMsis F T N C n) (fun _ => false) B a 1 q d k 0 ∧
      advMsis F T N C n B.shadow = Standard.wins Standard.msis (toMsis F T N C n) false B a k 0
end OneMore

namespace Marked
/-- The classical bound, with `x` in place of the generator's term and `y` in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : StrongAdversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A' := first F T N A; let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (both F T N A) + n ^ 2 / 2 ^ 387 + bound n ε
    (advPrf F T N C A' + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + x ((Solver.generator F T N C).run A ()) + advLock F T N C A')
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumStrongAdversary F T N) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : StrongAdversary F T N := B.shadow; let A' := first F T N A; let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (both F T N A) + D * n / 2 ^ 379 + quantumBound D ε
    (advPrf F T N C A' + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + x ((Solver.generator F T N C).run A ()) + advLock F T N C A')
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the counts and the chance of the quantum program for MSIS. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : StrongAdversary F T N) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    Standard.Few (Solver.forger F T N C) (Solver.generator F T N C) A (qH + own)) ∧
  ∀ (B : QuantumStrongAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (Solver.forger F T N C) (Solver.generator F T N C) B q d (own + 2 * h) ∧
    ∀ a, let k := 2 ^ 24 * (M + 2) + 1 * h
      Lifts (Solver.msis F T N C) (fun _ => false) B a 1 q d k 0 ∧
      OneMore.advMsis F T N C 2 (both F T N B.shadow) = Standard.wins Standard.msis (Solver.msis F T N C) false B a k 0
end Marked
end Graupel
