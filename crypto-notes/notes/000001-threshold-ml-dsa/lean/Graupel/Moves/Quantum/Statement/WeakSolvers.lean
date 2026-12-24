import Graupel.Moves.Quantum.Statement.Solvers
import Graupel.Moves.Quantum.Statement.Weak
/-! # Across resharing, by weak tests: the reductions to IND-CCA are quantum programs with counted calls

The terms on the hash, the table, the generator, the lock and key-only forgery are those of Statement/Claim, so
Statement/Solvers names and counts their programs. Here the solvers of IND-CCA are named. Each is a quantum program of
Adaptive/Tables for one slot, on the adversary's registers. It plays the whole game once, with its challenge in place of the
slot's capsule and secret, reads each secret as its symbol, and stops when a corruption shows the slot. A tester tests each
layer weakly for calls that hold a hidden secret, measures the inputs after a find, and accepts if they hold its challenge
key. It also accepts if another slot has this key. A reader plays in the same way up to a uniform call, and accepts if this
call names the slot's capsule.

Lean counts calls, and no gates, time or memory. The work that Statement/Solvers lists for the solvers of IND-CCA lies
outside the counts here too. A walk of J steps takes 6 J + 12 solvers for each slot, which is 108 at J = 16, or 2 ^ 46.8
solvers at 2 ^ 40 slots. Before each layer a solver compares each call with all hidden secrets in superposition and turns
one qubit by a fixed angle. A turn that is off by a small angle adds up to d times this angle to each root, for d layers (by
hand), and no term holds this. As written, a solver also tests all pairs of secrets and of capsules at each call, 2 ^ 80
pairs at 2 ^ 40 slots and 2 ^ 122 at 2 ^ 61, though one test at the start serves. Solvers stop on equal capsules, and a
reader gives up on equal secrets. No claim writes these programs in the usual model of quantum queries. After the ideal key
generation they draw from the sampler that the adversary names, so their advantages have content only where it is code.
FromStandard has the limits of that claim in Statement/Solvers. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Adaptive.Tables (Box)
open Adaptive.Tables.Box (symbols wsolver namer wins)
open Graupel.Adaptive.After (Drift)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (σ : Seeded kem) (n : L.Place → ℕ) (back : Bool)
  (B : QuantumAdversary F S) (e : Slot L n)

/-- The solver for the slot e that tests each layer at the pass w. It reports classical finds too if cl is set. -/
def tester (cl : Bool) (w : ℝ) := wsolver symbols (probe F σ n back B) e cl w
/-- The solver for the slot e that reads one of N calls, in superposition or classical. -/
def reader (quantum : Bool) (N : ℕ) (w : ℝ) := namer symbols (probe F σ n back B) e quantum N w
/-- Their advantages against ML-KEM, beside the random oracles of the stores and of the players. -/
def advTester (cl : Bool) (w : ℝ) : ℝ := (Solver.problem kem L).cca (.random (laws Spot.law Oracles.dist)) fun i =>
  wins e <$> aside (fun _ => unif Key) ((tester F σ n back B e cl w).shadow i)
def advReader (quantum : Bool) (N : ℕ) (w : ℝ) : ℝ := (Solver.problem kem L).cca (.random (laws Spot.law Oracles.dist)) fun i =>
  Quantum.Weak.Shows (Box.State.Names e 0) <$> aside (fun _ => unif Key) ((reader F σ n back B e quantum N w).shadow i)
/-- The premise on the advantages speaks of these programs. It always holds with the number of slots for a and a'. -/
def Names : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) σ n (B : QuantumAdversary F S) q h s J,
  (∀ a a', Priced F σ n B q h s J a a' ↔ ∀ back,
    let reads (w : ℝ) := ∑ e, |advReader F σ n back B e true q w| ≤ a' ∧ ∑ e, |advReader F σ n back B e false (strings n h) w| ≤ a'
    (Box.Passes s J fun y => ∑ e, advTester F σ n back B e false (Real.tanh y) ≤ a) ∧ ∑ e, advTester F σ n back B e true 1 ≤ a ∧
      (Box.Passes s J fun y => reads (Real.tanh y)) ∧ reads 1) ∧ Priced F σ n B q h s J (slots n) (slots n)
/-- The program makes q calls in superposition in d layers, each one call of a random oracle. On every branch it makes at most
h + 2 ^ 17 (M + 1) classical calls, of which at most 256 times the sum of all n r ask to open a capsule. -/
def Counted {I Z α : Type} {V : Z → Type} (P : Quantum.Attacker I ((Beside L kem ⊕ kem.CT) ⊕ Z) (Two (Two Beside.Ans fun _ => Option Key) V) α)
    (q d h M : ℕ) : Prop :=
  P.Meets (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · 1) q d 0 ∧
  Proof.Solver.Asks P (fun _ => true) (h + 2 ^ 17 * (M + 1)) ∧ Proof.Solver.Asks P (onBelow Sum.isRight) (256 * ∑ r, n r)
/-- Each of these solvers is such a program, at each pass. -/
def Lifted : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) σ n (B : QuantumAdversary F S) q d h M u,
  Capped F B q d h M n u → ∀ back e b w, 0 ≤ w → w ≤ 1 →
  Counted n (tester F σ n back B e b w) q d h M ∧ ∀ N, Counted n (reader F σ n back B e b N w) q d h M
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (D : Drift S)
    (table : Bool → Adaptive.After.Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S) ε δ γ q d h M n u s J a a',
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Capped F B q d h M n u → 8 * d * q + strings n h < 2 ^ 256 → M ≤ 2 ^ 200 →
  0 < s → Priced F σ n B q h s J a a' → let A := B.shadow
  let limit (rel : Bool) (ε : ℝ) := bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F A) (beside n u s J a a' q d h)
    (under n u a a' δ γ q d h M) (table rel (central F A) + x ((Solver.generator D F rel).run A ()) + Adaptive.After.advLock rel D (central F A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F rel).run A))
  forge F S .opened A ≤ limit false ε ∧ forge F S .answered A ≤ limit true ε ∧ forgeBy F S Answered A ≤ limit true ε ∧
    forgeBy F S Opens A ≤ limit true ε ∧ forgeBy F S Clear A ≤ limit true (2 * ε)
/-- After both sources, the generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and
SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  BoundsWith x y Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct ∧
  BoundsWith x y Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Reshare.Moves.Steady.Weak
