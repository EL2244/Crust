import Graupel.Adaptive.Quantum.Statement.Solvers
import Graupel.Adaptive.Whole.Witness.Spec
import Graupel.KeySeed.StatementQuantum
/-! # Adaptive corruption with calls in superposition: witnesses, controls and sizes

The claims show that each classical adversary is a quantum one, so the witnesses and controls on the classical game hold
here, that a program which corrupts a party and then calls the PRF in superposition under a shown key meets the premises
and gets a small bound, that the classical layers do not keep their state at such calls, and how large the bound is.

No control shows that the terms in depth times calls are needed in this game. The probe measures nothing, and no witness
runs a step of a party before a call in superposition, so none reaches the kept coins, the loaded gate values or the fetched
strings of the two new layers. No witness covers the dealer on seeds. The figure 2 ^ (-130.91) for the evaluator's error is
that of the circuit's noise analysis. -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.Control
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-! ## Sizes -/
/-- The bound when no collision is found and all advantages are 0. -/
def size (q d h M : ℕ) (ε : ℝ) : ℝ := bound (d * q + calls (q + h) M) ε 0 0 0
/-- With 2 ^ 64 moves and 2 ^ 64 calls in superposition, the bound lies between 2 ^ (-121.5) and 2 ^ (-121.3) at depth 2 ^ 64,
and it is at most 2 ^ (-130.8) at depth 2 ^ 40. Control: it says nothing from D = 21 * 2 ^ 244 on,
which is 2 ^ 248.4, whatever the other terms are. -/
def Sizes : Prop := let ε : ℝ := 2 ^ (-130.91 : ℝ)
  2 ^ (-121.5 : ℝ) ≤ size (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) ε ∧ size (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) ε ≤ 2 ^ (-121.3 : ℝ) ∧
  size (2 ^ 64) (2 ^ 40) (2 ^ 64) (2 ^ 64) ε ≤ 2 ^ (-130.8 : ℝ) ∧
  ∀ D ε o m c, 21 * 2 ^ 244 ≤ D → 0 ≤ ε → 0 ≤ o → 1 ≤ bound D ε o m c

/-! ## Programs -/
/-- A classical adversary as a quantum program with no slot. -/
def classical (A : Adversary F T N) : QuantumAdversary F T N :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- It plays as A does, with no call in superposition. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N) qH M, Bounded F T N A qH M →
  (classical F T N A).shadow = A ∧ (classical F T N A).Caps Move.isOracle 1 0 0 qH
/-- For the thief of the classical controls all advantages in the bounds are 0, so the limit is the size above. With T
corruptions the thief wins with chance 1 - 2 ^ (-990) or more (Steals). -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (S : Finset Party) msg rel ε q d h M, 1 ≤ T → #S = T →
  limit F T N (thief F T N S msg) rel ε q d h M = size q d h M ε
/-- Corrupts party i. Then one slot, whose input holds all views with the same amplitude, reads the gate value of the pair
of i and j for the key of j, under the key that the corruption showed. The program returns f. -/
def probe (i j : Party) (f : Forgery types) : QuantumAdversary F T N :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .ask (.corrupt i) fun r : Option (History E) => .layer univ (fun view => call (Move.oracle (S := scheme F T N)
      (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) (.ret f)⟩
/-- The probe meets the counts with one call in superposition and one other move, and not with no slot. For T ≥ 2 its
corruption is served. If its signature has a long response, all advantages in the bounds are 0, though its shadow reads
2 ^ 512 points. The games answer each oracle call by one call of their oracles, and keep their states. -/
def Met : Prop := ∀ (E : Evaluator) (F : Primitives E) T N i j f, let B := probe F T N i j f
  B.Caps Move.isOracle 1 1 1 0 ∧ ¬ B.Caps Move.isOracle 1 0 1 0 ∧ (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) 1) ∧
  (2 ≤ T → (model F T N).adv (.random Query.law) ∅ (fun _ g => pure (g.log.Corrupt i)) B.shadow = 1) ∧
  (¬ Common.size (centred f.sig.z) < 524288 - 196 → ∀ rel ε q d h M, limit F T N B.shadow rel ε q d h M = size q d h M ε) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (model F T N).answer ∧ Law.Pointwise Move.isOracle (fun _ => true) 1 (answer F T N)

/-! ## The layers -/
/-- Control: the two layers of the classical claim do not answer calls in superposition. The first draws at some oracle
call, whichever calls below count as oracle calls, and the second sends a message at some look. The layers of the quantum
claim do answer them. -/
def Needed : Prop := ∀ (E : Evaluator) (F : Primitives E) n N,
  (∀ o c, ¬ (Wide.imitate F n N).Profile Wide.Call.isOra o c) ∧ (∀ c, ¬ (Sums.toSign E n).Profile Sums.Steady.looks Signer.Call.isOra c) ∧
  (Wide.Steady.imitate F n N).Profile Wide.Call.isOra Sums.Steady.looks (max · 2) ∧
  (Sums.Steady.toSign E n).Profile Sums.Steady.looks Signer.Call.isOra (max · 1)
set_option exponentiation.threshold 500 in
/-- The answers of each solver's oracles have a one-to-one code in a finite group, so the half of Lifts on the usual model
has content. -/
def Coded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel,
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Falls.Given E) (Falls.Moves F T N) (Forgery types) I R α) (o : Bool) : Prop :=
    KeySeed.Coded (Two R L.V) (Proof.Solver.oracles fun _ => o)
  Row (Falls.toCollision F T N) false ∧ Row (Solver.opening F T N rel) false ∧ Row (Solver.circular F T N rel) false ∧
  Row (Solver.generator F T N rel) false ∧ (∀ m, Row (Solver.lock F T N rel m) false) ∧ Row (Solver.forger F T N rel) true ∧
  Row ((Solver.forger F T N rel).comp Standard.toMlwe) true ∧ Row ((Solver.forger F T N rel).comp Standard.toStmsis) true ∧
  ∀ r, Row ((Solver.generator F T N rel).comp (Standard.toLwe r)) false
end Graupel.Adaptive.Steady
