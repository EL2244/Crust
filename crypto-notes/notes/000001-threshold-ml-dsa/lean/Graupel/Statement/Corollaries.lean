import Graupel.Statement.Solvers
import Graupel.Statement.LastMessage.Claim
import Graupel.Statement.LastMessage.Costs
import Graupel.Ending.Statement
import Graupel.Generator.Blocks.Statement
/-! # Graupel: the bounds on forgery with two terms replaced

The bounds on forgery have a term on key-only forgery of ML-DSA-65 and a term on the generator. The claims here put other
problems in their place: MLWE and SelfTargetMSIS at ML-DSA-65's own parameters, or chosen-message forgery of the stock
scheme, for the first term, and decision LWE modulo 769 for the second. Each new solver runs a reduction of the main
claims once. `Graupel/Ending` and `Graupel/Generator/Blocks` say what these steps assume and cost for classical programs, and
`StandardSolvers` names the quantum programs.

Each claim holds for both counts: a message counts as signed at the first online round, or at the last message. For the
second count the factor `2 ^ 1.21` falls on the whole term that replaces key-only forgery, so on MLWE too, where Theorem 1 of proofs/graupel.md has it on
SelfTargetMSIS alone. Neither count is the specification's release, which is later.

The dealer, the oracle model, static corruption, the caps, the premise on the evaluator and the floor of the bound are
those of the main claims. The other terms stay: ε, the PRF, the hash, circular security, which is no instance of LWE,
ring-LWE under the opening key, and the lock's problem, which is no usual instance of module-LWE. So the bounds do not
rest on ML-DSA's own problems alone. The LWE modulo 769 has noise from a ramp on 16 values, and each of its 60 solvers
takes up to `2 ^ 75` samples. Since the noise is bounded, that count is part of the assumption. The forger against the
stock scheme solves six systems of `2 ^ 47` linear inequalities in 256 unknowns, and its claim is classical. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The main claims at both moments -/
/-- The key-only forger against ML-DSA-65 that the claim for the moment names, as one layer around the adversary. -/
def forging : Moment →
    Layer (Given E) (Moves F T N) (Forgery types) ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig)
  | .opened => Solver.forger F T N C
  | .answered => LastMessage.Solver.forger F T N C
/-- The reduction to the generator that the claim for the moment names. -/
def telling : Moment → Layer (Given E) (Moves F T N) (Forgery types) Unit (fun _ : Unit => Streams × PlainBlock) Bool
  | .opened => Solver.generator F T N C
  | .answered => LastMessage.Solver.generator F T N C
/-- The terms on the opening key, circular security and the lock, which no claim here replaces. -/
def staying (A : Adversary F T N) : Moment → ℝ
  | .opened => advOpening F T N C A + advCircular F T N C A + advLock F T N C A
  | .answered =>
    LastMessage.advOpening F T N C A + LastMessage.advCircular F T N C A + LastMessage.advLock F T N C A
/-- The factor on the term for key-only forgery. -/
def factor : Moment → ℝ
  | .opened => 1
  | .answered => 2 ^ (1.21 : ℝ)
/-- The classical bound at each moment, with `x` in place of the generator's term and `y` in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
    (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N moment C A ≤ bound (calls qH M) ε (advPrf F T N C A moment + advCollision F T N C A)
    (staying F T N C A moment + x ((telling F T N C moment).run A ())) (factor moment * y ((forging F T N C moment).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N)
    (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N moment C A ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A moment + advCollision F T N C A)
    (staying F T N C A moment + x ((telling F T N C moment).run A ())) (factor moment * y ((forging F T N C moment).run A))

/-! ## The terms that are put in -/
/-- The sum of the advantages against ML-DSA-65's MLWE and SelfTargetMSIS of the two solvers that run the forger `B`. -/
def advLattices (B : Ladder.KeyOnly .rom) : ℝ :=
  World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B)
/-- The sum of 60 advantages against decision LWE modulo 769 in dimension 767 with noise on 16 values, one for each row
of a block, and the chance that one of the 120 secrets is zero. Each solver runs `D`. -/
def advLwe (D : Generator.Blocks.Teller) : ℝ :=
  ∑ h, |Generator.lweRamp 769 767 16 (Generator.Blocks.toLwe h D)| + 120 / 769 ^ 768

/-! ## The claims -/
/-- The bound with ML-DSA-65's own lattice problems in place of key-only forgery. -/
def FromLattices : Prop := UnforgeableWith (advantage generator) advLattices
/-- The bound with EUF-CMA of the stock signer in place of key-only forgery. The signer gives up after `L`
passes, for `L` from 814 to `2 ^ 64`. The forger asks for `2 ^ 38` signatures on messages that begin with `pre`, and `S` is any correct solver of the
linear systems that give `t₀`. -/
def FromStock : Prop := ∀ (L : ℕ) (pre : Bytes) (S : LowBits.Solver), 814 ≤ L → L ≤ 2 ^ 64 →
  UnforgeableWith (advantage generator) fun B =>
    World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)) + 1 / 2 ^ 199
/-- The bound with LWE in place of the generator. -/
def FromLwe : Prop := UnforgeableWith advLwe (World.rom.nma65 true)
/-- Both replacements together: LWE in place of the generator, and MLWE and SelfTargetMSIS in place of the forger's chance. -/
def FromLweAndLattices : Prop := UnforgeableWith advLwe advLattices
/-- The quantum bound with MLWE and SelfTargetMSIS in place of the forger's chance. -/
def QuantumFromLattices : Prop := QuantumUnforgeableWith (advantage generator) advLattices
/-- The quantum bound with both replacements. -/
def QuantumFromLweAndLattices : Prop := QuantumUnforgeableWith advLwe advLattices
end Graupel
