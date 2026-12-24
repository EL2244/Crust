import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Adaptive.Quantum.Statement.StrongAfter
import Graupel.Adaptive.Quantum.Statement.StrongMore
import Graupel.Adaptive.Quantum.Witness.StrongSpec
/-! # The strong form after an altered dealer, in the clear and on seeds: witnesses and controls

The first three claims hold for each adversary and each evaluator. By PlainWins each win at a release in the game of three
stages carries over, Won and the winning cases of Releases among them. By Unmoved the wins of StrongSpec carry over to the
change that moves nothing.

Excuses is the direct test of the excuse. It shows a positive chance and no number, on an evaluator that is no program, at
the count on ciphertexts and after the change that moves nothing. No claim tests the excuse after a change that moves a value,
in the clear or by answered attempts, and none shows two valid signatures at one point after such a change. On seeds a claim
shows that wins carry over, and none tests a bound. No witness here makes a call in superposition. The limits that StrongSpec
names hold here too. -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Control
open Classical Finset Common Common.Threshold Graupel.Adaptive.After.Control
open Graupel.Adaptive.Strong (Mark pointGoal forgePoints fromKeys)
open Graupel.Tamper.Release (Opens Clear)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-- The adversary's signature, listed k times. -/
def copies (k : ℕ) (A : Adversary S F T N) : Given E → Player S F T N Many :=
  fun y => (fun f => (f.origin, f.msg, List.replicate k f.sig)) <$> A y
/-- At each test, a plain forgery at a release wins by points as a list of one. -/
def PlainWins : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N test (A : Adversary S F T N),
  forgeBy S F T N test A ≤ forge F T N test (copies F T N 1 A)
/-- The empty list loses, and a signature given twice wins as often as given once. -/
def TwiceLoses : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N test (A : Adversary S F T N),
  forge F T N test (copies F T N 0 A) = 0 ∧ forge F T N test (copies F T N 2 A) = forge F T N test (copies F T N 1 A)
/-- Makes the empty choice and the change that moves nothing, and then runs A. -/
def unmoved (A : Threshold.Adversary (scheme F T N) α) : Given E → Player dealer F T N α :=
  around dealer F T N ∅ () nothing fun t _ => A (t, fun _ => none)
/-- For each goal that reads no hash of the record, A keeps its chance up to that of long errors of the dealer and gains
nothing, on ciphertexts and in the clear. The goal by points is such a goal. -/
def Unmoved : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  let Near (new old : ℝ) := new ≤ old ∧ old ≤ new + 2 ^ (-993 : ℝ)
  (∀ α (win : List Mark → Goal (scheme F T N) α) A, (∀ l, win l = win (l.map fun e => (e.1, none))) →
    Near (success F T N Clear win (unmoved F T N A)) ((fromKeys F T N true win).chance A) ∧
    (1 ≤ T → Near (success F T N Opens win (unmoved F T N A)) (Adaptive.Strong.success F T N win A))) ∧
  ∀ l, pointGoal F T N l = pointGoal F T N (l.map fun e => (e.1, none))
/-- All corruptions were served, and some candidate is a valid signature under a protected key that does not win by points. -/
def validExcused (msg : Bytes) (l : List Mark) : Goal (scheme F T N) (ByAttempt Sig × Prop) := fun y g =>
  (fun ok => y.2 ∧ ∃ a, ok a) <$> each 56 fun a => (y.1 a).elim (pure False) fun s => do
    let h : Threshold.Holding types := ⟨g.log.pub.pk, committee T N⟩
    let ok ← (model F T N).valid g.log 4 ⟨h, msg, s⟩
    let byPoint ← pointGoal F T N l (h, msg, [s]) g
    pure (ok ∧ ¬ byPoint)
/-- For some evaluator inside the premise, this event has a positive chance after the change that moves nothing, the run of the
honest coordinator of Liveness and fewer than T corruptions, for each hash and each honest setting. -/
def Excuses : Prop := ∃ E : Evaluator, Tamper.Correct E (2 ^ (-990 : ℝ)) ∧ ∀ (F : Primitives E) T N (C : Finset Party) (t : Task)
  (I : Finset Attempt) msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  0 < success F T N Opens (validExcused F T N msg) (unmoved F T N fun y => do
    let σ ← lifted F T N (Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t)
    let r ← Adaptive.Control.falls F T N C.toList
    pure (σ, ∀ j ∈ C, (r j).isSome))
/-- Each win on ciphertexts with an unaltered dealer carries over to the game on at most k seeds, up to the classical loss, which
is 1 at k = 0 and about 2 ^ (-247.6) at k = 128 (computed). The program is classical. -/
def SeededWins : Prop := ∀ (E : Evaluator) (F : Primitives E) T N α (win : List Mark → Goal (scheme F T N) α) A k,
  Adaptive.Strong.success F T N win A - KeySeed.loss 0 k ≤ (fromKeys F T N false win).seeded k fun i => (A i).via fun x => call (Sum.inl x)

/-! ## Quantum programs and solvers -/
/-- A classical adversary that lists signatures, as a quantum program with no slot. -/
def classical (A : Given E → Player dealer F T N Many) : Lister F T N :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun y => Quantum.after (A y) .ret⟩
/-- It plays as A does. The games from the keys on answer each oracle call by one call and keep their states. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  (∀ (A : Given E → Player dealer F T N Many) qH, (∀ x, Law.Calls (isOracle F T N) (A x) qH) →
    (classical F T N A).shadow = A ∧ (classical F T N A).Caps (isOracle F T N) 1 0 0 qH) ∧
  ∀ clear α (win : List Mark → Goal (scheme F T N) α), Law.Pointwise Move.isOracle (fun _ => true) 1 (fromKeys F T N clear win).answer
/-- For the thief of the classical controls as a list, all advantages in the bound are 0, that against MSIS among them. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) d msg D ε n, Disjoint C C' → 1 ≤ T → #C + #C' = T →
  limit F T N (advantage Graupel.generator) (World.rom.nma65 true) n (copies F T N 1 (thief dealer F T N C C' () d msg)) D ε =
    Adaptive.Steady.bound D ε 0 0 0
set_option exponentiation.threshold 500 in
/-- The answers of each solver's oracles have a one-to-one code in a finite group. -/
def Coded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N n,
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Reply dealer F T N) Many I R β) (o : Bool) : Prop :=
    KeySeed.Coded (Two R L.V) (Proof.Solver.oracles fun _ => o)
  Row (Solver.msis F T N n) false ∧ Row (Solver.collision F T N n) false ∧ Row (Solver.opening F T N n) false ∧
  Row (Solver.circular F T N n) false ∧ Row (Solver.generator F T N n) false ∧ (∀ m, Row (Solver.lock F T N n m) false) ∧
  Row (Solver.forger F T N n) true ∧ Row ((Solver.forger F T N n).comp Standard.toMlwe) true ∧
  Row ((Solver.forger F T N n).comp Standard.toStmsis) true ∧ ∀ r, Row ((Solver.generator F T N n).comp (Standard.toLwe r)) false
end Graupel.Adaptive.After.Strong.Control
