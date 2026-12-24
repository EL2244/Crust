import Graupel.Adaptive.Quantum.Statement.Solvers
import Graupel.Adaptive.Quantum.Statement.StrongLayers
/-! # Graupel under adaptive corruption: strong unforgeability against calls in superposition

The claims take up the strong form of Theorem 1 in proofs/adaptive-quantum-graupel.md, for a dealer with direct draws and
with v and b read from ciphertexts. The adversary, the premises, the bound and their limits are those of Claim, and the
limits of the notion are those of Strong.Release.Claim and Strong.Release.Points: a release does not fix which signature
comes out, the count is of attempts, and no honest signer learns the bit. A classical adversary is the case q = d = 0, and
no claim has a sharper bound for it.

By points, the bound adds the advantage against MSIS, at 11 more calls of the hash for each listed signature. For lists of up
to 2 ^ 61 signatures the figures are those of Claim. By hashes, the game takes one signature and a second, and the bound also
adds D c / 2 ^ 379 for two inputs of the hash of FIPS 204 with equal first 48 bytes, where c is the count of the classical
bound and D = d q + c. Theorem 1 of that file adds 2 ^ (-257) alone. With the figures of Claim this bound is 2 ^ (-80.6) and
2 ^ (-56.6) at 2 ^ 128 calls in depth 2 ^ 40 and 2 ^ 64. The term leads from about 2 ^ 129 calls on, and it voids the bound
from 2 ^ 169 and 2 ^ 157 calls at these depths, and from 2 ^ 188.5 classical calls (computed).

Each layer runs once the shadow, which is no feasible program, and Lifted names the quantum programs. The work that Solvers
and Strong.Release.Costs list lies outside the counts, the 2 ^ 189 to 2 ^ 200 tests among it. The forger's calls of the hash
have the count 2 ^ 99 alone here, at 2 ^ 64 moves and for n up to about 2 ^ 90. The reduction to MSIS plays the real game and
holds all secrets. At each step it counts the requested attempts for the cap, refused ones too, by no written algorithm. That
is about 2 ^ 140 steps by sorting and 2 ^ 194 by pairs at 2 ^ 64 moves, where MSIS costs about 2 ^ 176 (2 ^ 160 for a quantum
sieve). All other solvers decide the same test. The length n of the list has no cap. As written, unpacking it takes 2 ^ 146.5
steps at n = 2 ^ 61 and the test for spent points takes up to 2 ^ 180 if its chains are walked. These pass 2 ^ 164, the price
for a quantum solver, from n = 2 ^ 70 and from about 2 ^ 55 attempts and signatures (all counted by hand). MSIS stands as a term of its own,
so no claim ends at strong unforgeability of the stock signer. StrongMore has the count in the clear and a dealer on seeds,
and StrongAfter an altered dealer. Not covered: the one-more form, the counts at the opening and at the last message, key
generation and resharing. -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- A quantum program in the game's interface, with its output in α. -/
abbrev Player (α : Type) := Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α
/-- The first layers for a list of at most n signatures, and for a signature with a second one. -/
def sorted (n : ℕ) := (sifting F T N n).comp (packing F T N n)
def alone := (single F T N).comp (packing F T N 1)
/-- The reductions to MSIS for the two forms. -/
def msis (n : ℕ) := (sifting F T N n).comp (toMsis F T N n)
def msisBoth := (both F T N).comp (toMsis F T N 2)
/-- The bound on the terms of A, whose output is packed. -/
def limit (A : Adversary F T N) (D ε : ℝ) : ℝ := let B := Steady.central F T N A
  Steady.bound D ε (advCollision F T N A) (machinery B) (2 ^ (1.21 : ℝ) * advForgery B)
/-- One statement for all evaluators, committees and quantum adversaries with q calls in superposition in d layers, h
classical oracle calls and M other moves. -/
def Always (α : Type) (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), Player F T N α → ℝ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N B ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → p E F T N B ε q d h M
/-- The strong form by points, for lists of at most n signatures. -/
def ByPoints : Prop := Always Many fun _ F T N B ε q d h M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  forgePoints F T N B.shadow ≤ World.rom.msis65 ((msis F T N n).run B.shadow) +
    limit F T N ((sorted F T N n).run B.shadow) (d * q + calls (q + (h + 11 * n)) M) ε
/-- The strong form by commitment hashes. -/
def ByHashes : Prop := Always (Forgery types × Sig) fun _ F T N B ε q d h M => let c := calls (q + (h + 7)) M; let D := d * q + c
  forgeHashes F T N B.shadow ≤ World.rom.msis65 ((msisBoth F T N).run B.shadow) + D * c / 2 ^ 379 +
    limit F T N ((alone F T N).run B.shadow) D ε

/-! ## The reductions as quantum programs -/
namespace Solver
variable (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types))
/-- The reductions below the first layer P. -/
def collision := P.comp (Falls.toCollision F T N)
def opening := (P.comp (Steady.Solver.central F T N)).comp toOpening
def circular := (P.comp (Steady.Solver.central F T N)).comp toCircular
def generator := (P.comp (Steady.Solver.tableless F T N)).comp toBlocks
def lock (m : Fin 5) := ((P.comp (Steady.Solver.freshBlocks F T N)).comp toLock).comp (Centre.reduction (Sign.setup caps engine) m)
def forger := ((P.comp (Steady.Solver.freshBlocks F T N)).comp (Signer.late caps engine)).comp (Release.Marks.toForger caps engine)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
set_option exponentiation.threshold 500 in
/-- The bound on the advantages of these layers, with x for the generator's term and y for the forger's chance. -/
def replaced (A : Threshold.Adversary (scheme F T N) α) (D ε : ℝ) : ℝ :=
  Steady.bound D ε (Graupel.collision F ((collision F T N P).run A ()))
    (advantage openingLwe ((opening F T N P).run A ()) + advantage Graupel.circular ((circular F T N P).run A ()) +
      x ((generator F T N P).run A ()) + ∑ m, advantage lockLwe ((lock F T N P m).run A ()))
    (2 ^ (1.21 : ℝ) * y ((forger F T N P).run A))
set_option exponentiation.threshold 500 in
/-- Named quantum programs play these layers, with the counts of Steady.Solver.Lifted at own classical calls. The forger's own
calls of the hash have no count of their own. -/
def Rows (B : Player F T N α) (q d h own : ℕ) : Prop :=
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) α I R β) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (own + k * h) m
  Row (collision F T N P) false 1 0 ∧ Row (opening F T N P) false 2 1 ∧ Row (circular F T N P) false 2 1 ∧
  Row (generator F T N P) false 2 (2 ^ 64) ∧ (∀ m, Row (lock F T N P m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N P) true 2 0 ∧
  (∀ a k m, (capped (served (forger F T N P) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forger F T N P) (generator F T N P) B q d (own + 2 * h)
end Solver
/-- The terms of limit are the advantages of these layers, below each first layer and for each program. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (α : Type) (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types))
  (A : Threshold.Adversary (scheme F T N) α) D ε, limit F T N (P.run A) D ε = Solver.replaced F T N P (advantage Graupel.generator) (World.rom.nma65 true) A D ε
/-- The counts for both forms, and those of the reductions to MSIS. -/
def Lifted : Prop :=
  (Always Many fun _ F T N B _ q d h M => ∀ n, Solver.Rows F T N (sorted F T N n) B q d h (Steady.Solver.own M + 22 * n) ∧
    ∀ a, Lifts (msis F T N n) (fun _ => false) B a 1 q d (Steady.Solver.own M + 22 * n + h) 0) ∧
  Always (Forgery types × Sig) fun _ F T N B _ q d h M => Solver.Rows F T N (alone F T N) B q d h (Steady.Solver.own M + 14) ∧
    ∀ a, Lifts (msisBoth F T N) (fun _ => false) B a 1 q d (Steady.Solver.own M + 14 + h) 0
/-- Both bounds on the advantages of the named layers. The generator's term stays or gives way to LWE, and key-only forgery
stays or gives way to MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  (Always Many fun _ F T N B ε q d h M => ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (B.shadow i)) →
    forgePoints F T N B.shadow ≤ World.rom.msis65 ((msis F T N n).run B.shadow) +
      Solver.replaced F T N (sorted F T N n) x y B.shadow (d * q + calls (q + (h + 11 * n)) M) ε) ∧
  Always (Forgery types × Sig) fun _ F T N B ε q d h M => let c := calls (q + (h + 7)) M; let D := d * q + c
    forgeHashes F T N B.shadow ≤ World.rom.msis65 ((msisBoth F T N).run B.shadow) + D * c / 2 ^ 379 +
      Solver.replaced F T N (alone F T N) x y B.shadow D ε
end Graupel.Adaptive.Strong
