import Graupel.Statement.StandardSolvers
import Graupel.Statement.Resharing.Costs
import Graupel.Statement.Resharing.FromCca
import Graupel.Statement.Resharing.LastMessageCosts
/-! # Graupel across resharing: the bounds on forgery with terms replaced

These are the six claims of `Statement/Corollaries` and the solvers of `Statement/StandardSolvers` for the game with resharing,
for the count at the first online round and for the count at the last message. For the second count the factor
`2 ^ 1.21` falls on the whole term that replaces key-only forgery. The model, the premises and the floor ε + 2 ^ (-136.6)
are those of `Statement/Resharing/Claim`. SelfTargetMSIS is the form with two calls of the hash. `Standard.Layers` and
`Standard.Games` tie the layers that are counted here to the solvers that the bounds name.

Ring-LWE under the opening key, circular security and the lock's problem stay. So do the terms of `outer` on the hash, on the
PRF and on a game with many ML-KEM keys and capsules, which is no published problem. `FromCcaAndLattices` and
`QuantumFromCcaAndLattices`, which also take LWE for the generator, put IND-CCA with
one capsule in its place, at the price that `Statement/Resharing/FromCca` states. `Witness/LossSpec` has figures.

Beside the work that `Statement/Costs` and `Statement/Solvers` list, each solver draws 128 ML-KEM key pairs for each
committee, with no cap on the committees. It runs up to 2 ^ 40 encapsulations and decapsulations, and up to 2 ^ 52.8
products for the lists of new parties. The scheme kem is any structure, so the terms have content where it is code. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-- The key-only forger against ML-DSA-65 that the claim for the moment names, as one layer around the adversary. -/
def forging : Moment → Layer (Given F) (Moves F) (Forgery (types L kem.EK)) Standard.Instance Standard.Hash (Bytes × Sig)
  | .opened => Solver.forger F C
  | .answered => LastMessage.Solver.forger F C
/-- The reduction to the generator that the claim for the moment names. -/
def telling : Moment → Layer (Given F) (Moves F) (Forgery (types L kem.EK)) Unit (fun _ : Unit => Streams × PlainBlock) Bool
  | .opened => Solver.generator F C
  | .answered => LastMessage.Solver.generator F C
/-- The terms on the opening key, circular security and the lock, which no claim here replaces. -/
def staying (A : Adversary F) : Moment → ℝ
  | .opened => advantage openingLwe ((Solver.opening F C).run A ()) + advantage circular ((Solver.circular F C).run A ()) +
      ∑ m, advantage lockLwe ((Solver.lock F C m).run A ())
  | .answered => advantage openingLwe ((LastMessage.Solver.opening F C).run A ()) +
      advantage circular ((LastMessage.Solver.circular F C).run A ()) +
      ∑ m, advantage lockLwe ((LastMessage.Solver.lock F C m).run A ())
/-- The classical bound at each moment, with `x` in place of the generator's term and `y` in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
    (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  forge F moment C A ≤ bound (calls qH M) ε (outer F C moment A)
    (staying F C A moment + x ((telling F C moment).run A ())) (factor moment * y ((forging F C moment).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
    (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F moment C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C moment A)
    (staying F C A moment + x ((telling F C moment).run A ())) (factor moment * y ((forging F C moment).run A))

/-- MLWE and SelfTargetMSIS in place of the forger's chance. -/
def FromLattices : Prop := UnforgeableWith (advantage generator) advLattices
/-- EUF-CMA of the stock signer on ideal draws with a uniform matrix in place of the forger's chance, with the generator's
own term or with LWE. The signer gives up after the given number of passes. The forger asks for 2 ^ 38 signatures on
messages that begin with `pre`, and `S` is any correct solver of its six systems of 2 ^ 47 linear inequalities. There is no
quantum form. -/
def FromStock : Prop := ∀ (passes : ℕ) (pre : Bytes) (S : LowBits.Solver), 814 ≤ passes → passes ≤ 2 ^ 64 →
  let stock B := World.rom.euf65 false passes (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)) + 1 / 2 ^ 199
  UnforgeableWith (advantage generator) stock ∧ UnforgeableWith advLwe stock
/-- LWE in place of the generator. -/
def FromLwe : Prop := UnforgeableWith advLwe (World.rom.nma65 true)
/-- LWE in place of the generator, and MLWE and SelfTargetMSIS in place of the forger's chance. -/
def FromLweAndLattices : Prop := UnforgeableWith advLwe advLattices
/-- The quantum bound with MLWE and SelfTargetMSIS. -/
def QuantumFromLattices : Prop := QuantumUnforgeableWith (advantage generator) advLattices
/-- The quantum bound with LWE, MLWE and SelfTargetMSIS. -/
def QuantumFromLweAndLattices : Prop := QuantumUnforgeableWith advLwe advLattices
/-- The classical bound with IND-CCA of one capsule, LWE, MLWE and SelfTargetMSIS, for each cap on capsules that is kept. -/
def FromCcaAndLattices : Prop := ∀ (moment : Moment) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT)
  (C : Finset (Seat L)) (ε : ℝ) (ρ : Rates kem) (cap : Seat L → ℕ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) → Keeps F C moment A cap →
  forge F moment C A ≤ bound (calls qH M) ε (outerCca F C moment A ρ cap)
    (staying F C A moment + advLwe ((telling F C moment).run A ())) (factor moment * advLattices ((forging F C moment).run A))
/-- The same for the quantum bound. -/
def QuantumFromCcaAndLattices : Prop := ∀ (moment : Moment) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT)
  (C : Finset (Seat L)) (ε : ℝ) (ρ : Rates kem) (cap : Seat L → ℕ)
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  Keeps F C moment A cap → forge F moment C A ≤ quantumBound (d * q + calls (q + h) M) ε (outerCca F C moment A ρ cap)
    (staying F C A moment + advLwe ((telling F C moment).run A ())) (factor moment * advLattices ((forging F C moment).run A))
/-- The solvers of MLWE, SelfTargetMSIS and LWE and the forger against the stock signer keep the counts that they have for
one committee. For a quantum adversary, the terms of `outer` on ML-KEM and on the PRF are the advantages of the programs of
`Solver.Lifted`. The search for a collision of the hash calls no game, and its term stays as it is. -/
def StandardSolvers : Prop := ∀ (moment : Moment) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C,
  (∀ (A : Adversary F) (qH M : ℕ), (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    Standard.Few (forging F C moment) (telling F C moment) A (qH + 2 ^ 23 * (M + 2))) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (forging F C moment) (telling F C moment) B q d (2 ^ 23 * (M + 2) + 2 * h) ∧ ∀ a,
    let n := 2 ^ 23 * (M + 2) + 1 * h
    let many (real : Bool) := Standard.wins (kems L kem real) (Solver.capsules F C moment) false B a n (2 ^ 9 * (M + 2))
    let keyed (level : ℕ) (real : Bool) :=
      Standard.wins (prfs F real) (Solver.prf F C moment level) false B a n (2 ^ 14 * (M + 2))
    outer F C moment B.shadow = collision F ((toCollision F C).run B.shadow ()) + max 0 (many true - many false) +
      ∑ level ∈ {1, 2, 4, 5, 6}, |keyed level true - keyed level false|
/-- IND-CCA with one capsule as a game. The challenger opens each capsule but its own. -/
def Kem.game (kem : Kem) (real : Bool) : Game (kem.EK × kem.CT × Key) (fun _ : kem.CT => Option Key) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    (do let k ← sample kem.keygen; let y := kem.encaps k.1 (← sample (unif Key)); let u ← sample (unif Key)
        pure ((k.1, y.1, if real then y.2 else u), k.2, y.1))
    (fun c s => pure (if c = s.2 then none else some (kem.decaps s.1 c), s)) fun b _ => pure b
/-- The game has the advantage `Kem.cca`, and a quantum program that stands for a layer, as those of `Solver.CcaRows` do, wins
it with the chance of the layer's run. -/
def CcaGame : Prop := ∀ kem : Kem, (∀ D, kem.cca D = (kem.game true).chance D - (kem.game false).chance D) ∧
  ∀ real, Graupel.Solver.Hosted (kem.game real)
end Graupel.Reshare
