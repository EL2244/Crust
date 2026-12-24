import Common.Ladder.Statement.Pruned
import Graupel.Statement.Challengers
import Graupel.Statement.Corollaries
/-! # Graupel: quantum solvers of MLWE, SelfTargetMSIS and LWE

The quantum claims of `Corollaries` name advantages of programs that run the adversary's shadow, which is no feasible
program. This file names a quantum program for each of these terms and counts its calls, as it does for classical
adversaries. Each solver is one more layer below the key-only forger or below the reduction to the generator, and each
problem is written as a game. The quantum program that runs the adversary once under all layers has, in that game, the
chance that the term names. The claims here are for one committee, and `Reshare/Statement/Corollaries` has them across
resharing.

**The problems.** SelfTargetMSIS is the form with the two calls of the hash that FIPS 204 makes. The published form has
one oracle. For classical solvers `Few` takes the step to it, at a loss near n ^ 2 / 2 ^ 384, under 2 ^ (-207) at 2 ^ 84
calls and 2 ^ 64 messages. For quantum solvers no claim takes it. The library's step (`Quantum.OneOracleQuantum`) is stated
for a solver that calls the hash alone, so it does not apply to a solver with private oracles as it stands. It also asks
for a quantum-secure permutation and loses D / 2 ^ 156 or more, for D = 2 q + n + 2. At the count n below, that is 2 ^ (-131)
from two messages on and 2 ^ (-69) at 2 ^ 64 messages, which outweighs all small terms of the bound. The LWE modulo 769
has noise from a ramp with mean 5, so it is no usual instance, and the count of samples is part of the assumption.

**The costs.** The counts are those of the forger and of the generator's solver in `Solvers`. They bind calls alone, so each
row has content through its written layers. The costs that no claim counts are those of `Solvers` too: the evaluator, the
written values that are read in superposition, the two tables of the forger, and the private random oracles beside the
game. So each term is an advantage beside random oracles on unboundedly many points. The solvers of MLWE and
SelfTargetMSIS add at most four classical calls of the hash. A solver of LWE takes 2,048 classical samples for each block.
It inverts two matrices of size 768 once, and it multiplies each sample by one of them and takes up to 59 inner
products, which is between 2 ^ 94 and 2 ^ 95 products at 2 ^ 75 samples. No quantum program is named for chosen-message
forgery of the stock scheme. -/
noncomputable section
namespace Graupel.Standard
open Classical Function Matrix Common Common.Threshold
open Graupel.Proof.Solver (Host Lifts beside capped served)
open Graupel.Generator (Sample)
variable {I Q α I' Q' α' σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The seed, the matrix and a vector: a key for the forger, and an instance of MLWE or SelfTargetMSIS. -/
abbrev Instance := (Rho × Mat) × Vec 6 Fq
/-- The answers of the hash of FIPS 204. -/
abbrev Hash : Bytes → Type := fun _ => Out
/-- The answers of the oracle for LWE samples. -/
abbrev Samples : Unit → Type := fun _ => Sample 769 767

/-! ## The problems as games -/
/-- Decision MLWE of ML-DSA-65 beside the hash as a random oracle: t is A s₁ + s₂ for a stock key, or uniform. -/
def mlwe (real : Bool) : Game Instance Hash Bool := .on (fun _ : Bytes => unif Out)
  (do let a ← sample (unif (Rho × Mat)); let t ← sample (if real then Stock.key.map (image a.2) else unif _); pure ((a, t), ()))
  (fun x u => (·, u) <$> call x) fun b _ => pure b
/-- SelfTargetMSIS of ML-DSA-65, for a uniform matrix and target, with the hash called twice as Verify calls it. This is not
the published form with one oracle. -/
def stmsis : Game Instance Hash World.Target := .on (fun _ : Bytes => unif Out)
  (do let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq)); pure ((a, t), a.2, t))
  (fun x k => (·, k) <$> call x) fun (mu, w1, z) (A, t) => do
    let (_, c) ← challengeOf call mu w1
    pure (decide (mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
      size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t))) ≤ 724481))
/-- Decision LWE modulo 769 in dimension 767 with noise from the ramp on 16 values, for 2 ^ 75 samples. -/
def lwe (real : Bool) : Game Unit Samples Bool := oracleGame (2 ^ 75) (unif (Fin 767 → ZMod 769)) fun s _ =>
  if real then do let a ← unif (Fin 767 → ZMod 769); let e ← Generator.ramp 16; pure (a, a ⬝ᵥ s + e.val) else unif _
/-- The games have the advantages that `Common/Hardness` and `Graupel/Generator` define. The first two take calls of the hash
in superposition, and the solvers of the third make classical calls to it. -/
def Games : Prop :=
  (∀ D : Instance → Common.P Bool,
    World.rom.mlwe65 (fun a t => (· = true) <$> D (a, t)) = (mlwe true).chance D - (mlwe false).chance D) ∧
  (∀ S : Instance → Common.P World.Target, World.rom.stmsis65 (curry S) = stmsis.chance S) ∧
  (∀ D : Prog Unit Samples Bool, Asks D (2 ^ 75) → Generator.lweRamp 769 767 16 ((· = true) <$> D) =
    (lwe true).chance (fun _ => D) - (lwe false).chance fun _ => D) ∧
  Host (fun _ => true) stmsis ∧ ∀ real, Host (fun _ => true) (mlwe real) ∧ Solver.Hosted (lwe real)

/-! ## The solvers as layers -/
/-- A layer with no private oracle, whose first step fixes its state. -/
def simple (first : I' → Prog Q' R' (I × σ)) (answer : σ → (x : Q) → Prog Q' R' (R x)) (last : α → σ → Prog Q' R' α') :
    Layer I R α I' R' α' :=
  let up {β : Type} (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun y => call (Sum.inl y)
  ⟨σ, Empty, Nothing, fun e => e.elim, fun i => up (first i), fun x s => (·, s) <$> up (answer s x), fun a s => up (last a s)⟩
/-- Runs a forger on the instance as a key, passes its calls of the hash on, and accepts if it forges. -/
def toMlwe : Layer Instance Hash (Bytes × Sig) Instance Hash Bool := simple (fun k => pure (k, k)) (fun _ => call)
  fun f k => (fun ok : Prop => decide ok) <$> accepts call 55 (.of k.1 k.2) f.1 f.2
/-- The same run, which reads μ, w₁ and z off the forgery. -/
def toStmsis : Layer Instance Hash (Bytes × Sig) Instance Hash World.Target := simple (fun k => pure (k, k)) (fun _ => call)
  fun f k => (fun r => (r.1, r.2.1, f.2.z)) <$> recompute call (.of k.1 k.2) f.1 f.2
/-- Answers each call for a block from 2,048 samples of LWE, with the problem's secret in the row r. -/
def toLwe (r : Fin 60) : Layer Unit (fun _ : Unit => Streams × PlainBlock) Bool Unit Samples Bool := simple
  (fun _ => do
    let U ← sample (unif (Fin 2 → GL (Fin 768) (ZMod 769)))
    let k ← sample (given (unif (Generator.Secrets 769 767 60 2)) fun k => ∀ r o, k r o ≠ 0)
    pure ((), U, k))
  (fun s _ => Generator.Blocks.block.via (Generator.answer r s.1 s.2)) fun b _ => pure b
/-- The layers run as the solvers that `advLattices` and `advLwe` name. -/
def Layers : Prop :=
  (∀ (B : Ladder.KeyOnly .rom) a t, (· = true) <$> toMlwe.run B (a, t) = Ladder.toMlwe .rom true 55 B a t ∧
    toStmsis.run B (a, t) = Ladder.toStmsis .rom true B a t) ∧
  ∀ r (D : Generator.Blocks.Teller), (· = true) <$> (toLwe r).run (fun _ => D) () = Generator.Blocks.toLwe r D

/-! ## The solvers below a forger f and a reduction g to the generator -/
section
variable (f : Layer I R α Instance Hash (Bytes × Sig)) (g : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool)
/-- Around the classical adversary A, the solvers of MLWE and SelfTargetMSIS call the hash at most n times, and a solver of
LWE asks for at most 2 ^ 75 samples. The forger against the stock signer asks for 2 ^ 38 signatures and calls the hash at
most 2 ^ 38 + n times. The solver of SelfTargetMSIS gives one of the published form. -/
def Few (A : I → Prog Q R α) (n : ℕ) : Prop :=
  (∀ k, Asks ((f.comp toMlwe).run A k) n ∧ Asks ((f.comp toStmsis).run A k) n) ∧
  (∀ r, Asks ((g.comp (toLwe r)).run A ()) (2 ^ 75)) ∧
  (∀ pre S k, let stock := LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (f.run A)) k
    Law.Calls Sum.isRight stock (2 ^ 38) ∧ Law.Calls Sum.isLeft stock (2 ^ 38 + n)) ∧
  World.rom.stmsis65 (Ladder.toStmsis .rom true (f.run A)) ≤
    Ladder.stmsisPublished (Ladder.toOne fun a t => prune ((f.comp toStmsis).run A (a, t))) + Ladder.oracleLoss n
/-- The chance that the quantum program for the layer L around B, stopped at n classical oracle calls (those to the problem among them if o holds) and m other calls to
the problem, wins the game Γ beside the layer's private oracles. -/
def wins (Γ : Game I' R' α') (L : Layer I R α I' R' α') (o : Bool) (B : Quantum.Attacker I Q R α) (a : α') (n m : ℕ) : ℝ :=
  (beside Γ L.ν).chance (capped (served L B) (fun _ => o) a n m).shadow
/-- Around the quantum adversary B with q calls in superposition in d layers, each solver is a quantum program that answers
such a call by a routine of at most two oracle calls, and makes at most n classical oracle calls. At most one call of a
routine goes to the hash of MLWE's or SelfTargetMSIS's game. In the usual model the program makes at most 4 q calls in
4 d layers, if the answers of its oracles have a finite code, and no claim says how many of these go to the hash. A solver of LWE asks for at most 2 ^ 75 samples. The
terms advLattices and advLwe on the shadow are the advantages of these programs. -/
def Solved (B : Quantum.Attacker I Q R α) (q d n : ℕ) : Prop := ∀ (a : Bool) (a' : World.Target),
  let decider := f.comp toMlwe
  let finder := f.comp toStmsis
  let row (r : Fin 60) := g.comp (toLwe r)
  let Once {β : Type} (L : Layer I R α Instance Hash β) (b : β) : Prop := Lifts L (fun _ => true) B b 2 q d n 0 ∧
    (capped (served L B) (fun _ => true) b n 0).Meets (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0
  Once decider a ∧ Once finder a' ∧ (∀ r, Lifts (row r) (fun _ => false) B a 2 q d n (2 ^ 75)) ∧
  advLattices (f.run B.shadow) =
    wins (mlwe true) decider true B a n 0 - wins (mlwe false) decider true B a n 0 + wins stmsis finder true B a' n 0 ∧
  advLwe (g.run B.shadow ()) = ∑ r,
    |wins (lwe true) (row r) false B a n (2 ^ 75) - wins (lwe false) (row r) false B a n (2 ^ 75)| + 120 / 769 ^ 768
end

/-! ## The claims, for both counts -/
/-- The counts for a classical adversary with qH oracle calls and M messages. -/
def Costs : Prop := ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) (qH M : ℕ),
  Bounded F T N A qH M → Few (forging F T N C moment) (telling F T N C moment) A (qH + 2 ^ 23 * (M + 2))
/-- The quantum programs, for an adversary with q calls in superposition in d layers, h classical oracle calls and M
messages. -/
def Lifted : Prop := ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) T N C (B : QuantumAdversary F T N) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  Solved (forging F T N C moment) (telling F T N C moment) B q d (2 ^ 23 * (M + 2) + 2 * h)
/-- The games are the problems, the layers are the solvers, and their calls are counted. -/
def Claims : Prop := Games ∧ Layers ∧ Costs ∧ Lifted
end Graupel.Standard
