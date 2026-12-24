import Graupel.Adaptive.Quantum.Statement.StrongClaim
import Graupel.Adaptive.Quantum.Witness.Spec
import Graupel.Statement.Liveness
import Graupel.Witness.Strong.Spec
/-! # The strong forms under adaptive corruption: witnesses and controls

The first four claims hold for each adversary and each evaluator. By PlainWins each win at a release carries over to both
games, Won and the first case of Releases among them. The two signatures of TwinsWin lie at w₁ = 0, so they win by their
point alone unless a released attempt picked it. No claim shows two valid signatures at the point of a released attempt,
which is the one place where the case of two signatures decides.

Excuses is the direct test of the excuse. Its event asks for a valid signature, so it has chance 0 in a game that excuses
nothing. It shows a positive chance and no number, on an evaluator that is no program. Its corruptions come after the run and
may take the least signer, but all signers picked the same point, so no claim tests whose pick is excused. No claim has a
corruption inside a signing run, bounds the hashes that an attempt excuses, or shows that the term on MSIS or the terms in depth
times calls are needed. The probe measures nothing and shows no valid signature. No claim shows one valid signature that
wins at another point or hash on a message with a released attempt, tests an unreleased attempt beside a released one, or
wins a broken variant. -/
noncomputable section
namespace Graupel.Adaptive.Strong.Control
open Classical Finset Common Common.Threshold Graupel.Adaptive.Control
open Graupel.Control (stopped twins)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-- The adversary's signature, listed k times, and given as both signatures. -/
def copies (k : ℕ) (A : Adversary F T N) : Threshold.Adversary (scheme F T N) Many :=
  fun y => (fun f => (f.origin, f.msg, List.replicate k f.sig)) <$> A y
def doubled (A : Adversary F T N) : Threshold.Adversary (scheme F T N) (Forgery types × Sig) := fun y => (fun f => (f, f.sig)) <$> A y
/-- A plain forgery at a release wins by hashes, and so by points too (OffHashOffPoint). -/
def PlainWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N),
  forgeUnreleased F T N A ≤ forgeHashes F T N (doubled F T N A)
/-- A signature that is given twice wins by hashes only if it is valid and its hash is not excused, and then it lies at a
point that no released attempt picked. -/
def OffHashOffPoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N),
  forgeHashes F T N (doubled F T N A) ≤ forgePoints F T N (copies F T N 1 A)
/-- The empty list loses, and a signature given twice wins by points as often as given once. -/
def TwiceLoses : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary F T N),
  forgePoints F T N (copies F T N 0 A) = 0 ∧ forgePoints F T N (copies F T N 2 A) = forgePoints F T N (copies F T N 1 A)
/-- For the key and the message that A names, each released attempt of a request excuses one point at most. -/
def OnePoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N A, success F T N
  (fun l (x : Threshold.Holding types × Bytes) g => (fun p => ∃ f : Request types → Attempt → Bytes, ∀ y ∈ p, ∃ r o a z,
    r.share = x.1 ∧ r.msg = x.2 ∧ ReleasedOn F T N g.log l r o a z ∧ y = f r a) <$> picked F T N g.log l x.1 x.2) A = 1
/-- If all blocks pass, two signatures at one point win both games after a whole run and fewer than T corruptions, for each
fixed function lie that the coordinator applies to the values it reports. -/
def TwinsWin : Prop := Passing fun _ F T N t I msg => ∀ lie (C : Finset Party), #C < T →
  let A : Threshold.Adversary (scheme F T N) (Forgery types × Sig) := fun y => do
    let _ ← lifted F T N (stopped F T N lie y.1.pk t I msg t.signers); let _ ← Adaptive.Control.falls F T N C.toList
    lifted F T N (twins F T N y.1.pk msg)
  forgePoints F T N (fun y => (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> A y) = 1 ∧ forgeHashes F T N A = 1
/-- All corruptions were served, and some candidate is a valid signature under a protected key that wins neither game. -/
def validExcused (msg : Bytes) (l : List Mark) : Goal (scheme F T N) (ByAttempt Sig × Prop) := fun y g =>
  (fun ok => y.2 ∧ ∃ a, ok a) <$> each 56 fun a => (y.1 a).elim (pure False) fun s => do
    let f : Forgery types := ⟨⟨g.log.pub.pk, committee T N⟩, msg, s⟩
    let ok ← (model F T N).valid g.log 4 f
    let byPoint ← pointGoal F T N l (f.origin, msg, [s]) g
    let byHash ← hashGoal F T N l (f, s) g
    pure (ok ∧ ¬ byPoint ∧ ¬ byHash)
/-- For some evaluator inside the premise, this event has a positive chance after the run of the honest coordinator of
Liveness and fewer than T corruptions, for each hash and each honest setting. -/
def Excuses : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ ∀ (F : Primitives E) T N (C : Finset Party) (t : Task) (I : Finset Attempt) msg,
  #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  0 < success F T N (validExcused F T N msg) fun y => do
    let σ ← lifted F T N (Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t)
    let r ← Adaptive.Control.falls F T N C.toList
    pure (σ, ∀ j ∈ C, (r j).isSome)

/-! ## Quantum programs, solvers and sizes -/
/-- A classical adversary as a quantum program with no slot. -/
def classical (A : Threshold.Adversary (scheme F T N) α) : Strong.Player F T N α :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- It plays as A does. The game with the record answers each oracle call by one call and keeps its state. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  (∀ α (A : Threshold.Adversary (scheme F T N) α) qH, (∀ x, Law.Calls Move.isOracle (A x) qH) →
    (classical F T N A).shadow = A ∧ (classical F T N A).Caps Move.isOracle 1 0 0 qH) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (answer F T N)
/-- For the thief of the classical controls, as a list and as two signatures, all advantages in the bounds are 0. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (S : Finset Party) msg D ε n, 1 ≤ T → #S = T →
  let A := thief F T N S msg
  World.rom.msis65 ((msis F T N n).run (copies F T N 1 A)) = 0 ∧ World.rom.msis65 ((msisBoth F T N).run (doubled F T N A)) = 0 ∧
  limit F T N ((sorted F T N n).run (copies F T N 1 A)) D ε = Steady.bound D ε 0 0 0 ∧
  limit F T N ((alone F T N).run (doubled F T N A)) D ε = Steady.bound D ε 0 0 0
/-- The probe of Spec with the output a, and a program with one slot that reads the PRF under a fixed key on all views. -/
def probe (i j : Party) (a : α) : Strong.Player F T N α :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .ask (.corrupt i) fun r : Option (History E) => .layer univ (fun view => call (Move.oracle (S := scheme F T N)
      (.inr (r.elim 0 (·.1.secrets.keys j), .gate (min i j) (max i j) view j)))) (.ret a)⟩
def reader (a : α) : Strong.Player F T N α :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .layer univ (fun view => call (Move.oracle (S := scheme F T N) (.inr (0, .gate 0 1 view 1)))) (.ret a)⟩
/-- With the empty list the probe meets the premises of ByPoints with one call in superposition, and not with none, its
corruption is served for T ≥ 2, and all advantages in its bound are 0. With a long response given twice, the same holds by
hashes. -/
def Probed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N i j D ε,
  (∀ h msg n, let B := probe F T N i j ((h, msg, []) : Many)
    B.Caps Move.isOracle 1 1 1 0 ∧ ¬ B.Caps Move.isOracle 1 0 1 0 ∧ (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) 1) ∧
    (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) ∧ World.rom.msis65 ((msis F T N n).run B.shadow) = 0 ∧
    limit F T N ((sorted F T N n).run B.shadow) D ε = Steady.bound D ε 0 0 0 ∧
    (2 ≤ T → (model F T N).adv (.random Query.law) ∅ (fun _ g => pure (g.log.Corrupt i)) B.shadow = 1)) ∧
  ∀ f : Forgery types, ¬ Common.size (centred f.sig.z) < 524288 - 196 → let B := probe F T N i j (f, f.sig)
    B.Caps Move.isOracle 1 1 1 0 ∧ (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) 1) ∧
    World.rom.msis65 ((msisBoth F T N).run B.shadow) = 0 ∧ limit F T N ((alone F T N).run B.shadow) D ε = Steady.bound D ε 0 0 0
/-- The second program meets the counts with one call in superposition and no move, so Lifted gives it a solver of MSIS with
routines of one call. Control: this solver does not lift with routines that call nothing, since its private cells count. -/
def NotFree : Prop := ∀ (E : Evaluator) (F : Primitives E) T N n (x : Many), (reader F T N x).Caps Move.isOracle 1 1 1 0 ∧
  (∀ y, Law.Calls (!Move.isOracle ·) ((reader F T N x).shadow y) 0) ∧
  ∀ a q d M m, 3 ≤ M → ¬ Proof.Solver.Lifts (msis F T N n) (fun _ => false) (reader F T N x) a 0 q d M m
set_option exponentiation.threshold 500 in
/-- The answers of the oracles of each solver below the first layer P have a one-to-one code in a finite group. -/
def Codes (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) : Prop :=
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) α I R β) (o : Bool) : Prop :=
    KeySeed.Coded (Two R L.V) (Proof.Solver.oracles fun _ => o)
  Row (Solver.collision F T N P) false ∧ Row (Solver.opening F T N P) false ∧ Row (Solver.circular F T N P) false ∧
  Row (Solver.generator F T N P) false ∧ (∀ m, Row (Solver.lock F T N P m) false) ∧ Row (Solver.forger F T N P) true ∧
  Row ((Solver.forger F T N P).comp Standard.toMlwe) true ∧ Row ((Solver.forger F T N P).comp Standard.toStmsis) true ∧
  ∀ r, Row ((Solver.generator F T N P).comp (Standard.toLwe r)) false
/-- This holds for both forms and for the reductions to MSIS. -/
def Coded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N n, Codes F T N (sorted F T N n) ∧ Codes F T N (alone F T N) ∧
  KeySeed.Coded (Two (fun _ : Bytes => Out) (msis F T N n).V) (Proof.Solver.oracles fun _ => false) ∧
  KeySeed.Coded (Two (fun _ : Bytes => Out) (msisBoth F T N).V) (Proof.Solver.oracles fun _ => false)
/-- The term that the form by hashes adds. -/
def clash (q d h M : ℕ) : ℝ := let c := calls (q + (h + 7)) M; (d * q + c) * c / 2 ^ 379
/-- At depth 2 ^ 64, 2 ^ 64 classical calls and 2 ^ 64 moves, the term is at most 2 ^ (-154) for 2 ^ 64 calls in superposition,
and it lies between 2 ^ (-58) and 2 ^ (-57) for 2 ^ 128. Control: it makes the bound void from d q ^ 2 = 2 ^ 378 on and from
2 ^ 189 classical calls on. -/
def Clash : Prop := clash (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 154 ∧
  1 / 2 ^ 58 ≤ clash (2 ^ 128) (2 ^ 64) (2 ^ 64) (2 ^ 64) ∧ clash (2 ^ 128) (2 ^ 64) (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 57 ∧
  ∀ q d h M : ℕ, 2 ^ 378 ≤ d * q ^ 2 ∨ 2 ^ 189 ≤ h → 1 ≤ clash q d h M
end Graupel.Adaptive.Strong.Control
