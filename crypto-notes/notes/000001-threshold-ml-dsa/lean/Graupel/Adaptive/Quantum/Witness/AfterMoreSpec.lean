import Graupel.Adaptive.Quantum.Statement.AfterMore
import Graupel.Adaptive.Quantum.Witness.StrongAfterSpec
/-! # After an altered dealer, by hashes and on seeds: witnesses and controls

By Tied the witnesses on the plain goals and on the goal by points carry over. The claims here are on the goal by hashes and on
seeds. Excuses is the direct test of the excuse. It shows a positive chance and no number, on an evaluator that is no program,
at the count on ciphertexts and after the change that moves nothing. No claim tests the excuse after a change that moves a
value, in the clear or by answered attempts.

The limits that StrongSpec names hold here too. No claim shows two valid signatures at the hash of a released attempt, which
is the one place where the case of two signatures decides. None bounds the hashes that an attempt excuses, tests whose pick
is excused, or shows that the term on MSIS or the term D c / 2 ^ 379 is needed. The programs with a call in superposition
measure nothing and show no valid signature, and no claim shows that their corruptions are served. Their bounds are read by
hashes and with the two terms kept. -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Common Common.Threshold KeySeed
open Graupel.Adaptive.After.Strong.Control (unmoved)
open Graupel.Adaptive.Strong (Mark hashGoal)
open Graupel.Tamper.Release (Opens Clear)
/-- The game answers each oracle call by one call and keeps its state. A plain forgery at a release, given as both signatures,
wins by hashes. Each win carries over to the game on at most k seeds, up to the classical loss, which is 1 at k = 0. -/
def Wins : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N test,
  (∀ α (win : List Mark → Goal (scheme F T N) α), Law.Pointwise (isOracle F T N) (fun _ => true) 1 (fromKeys S F T N test win).answer ∧
    ∀ A k, (fromKeys S F T N test win).chance A - loss 0 k ≤ (fromKeys S F T N test win).seeded k fun i => (A i).via fun x => call (Sum.inl x)) ∧
  ∀ A : Adversary S F T N, forgeBy S F T N test A ≤ (fromKeys S F T N test (hashGoal F T N)).chance fun y => (fun f => (f, f.sig)) <$> A y
/-- After each change and at each test, a signature that is given twice wins by hashes at most as often as by points. -/
def OffHashOffPoint : Prop := ∀ (E : Evaluator) (F : Primitives E) T N test (A : Adversary dealer F T N),
  (fromKeys dealer F T N test (hashGoal F T N)).chance (fun y => (fun f => (f, f.sig)) <$> A y) ≤
    Strong.forge F T N test (Strong.Control.copies F T N 1 A)
/-- After the empty choice and the change that moves nothing, an adversary keeps its chance at each goal, the goal by hashes
among them, up to that of long errors of the dealer, and gains nothing, on ciphertexts and in the clear. -/
def Unmoved : Prop := ∀ (E : Evaluator) (F : Primitives E) T N α (win : List Mark → Goal (scheme F T N) α) A,
  let Near (new old : ℝ) := new ≤ old ∧ old ≤ new + 2 ^ (-993 : ℝ)
  Near ((fromKeys dealer F T N Clear win).chance (unmoved F T N A)) ((Adaptive.Strong.fromKeys F T N true win).chance A) ∧
  (1 ≤ T → Near ((fromKeys dealer F T N Opens win).chance (unmoved F T N A)) (Adaptive.Strong.success F T N win A))
/-- For some evaluator inside the premise, after this change, the run of the honest coordinator of Liveness and fewer than T
served corruptions, a valid signature wins neither by points nor by hashes with positive chance. -/
def Excuses : Prop := ∃ E : Evaluator, Tamper.Correct E (2 ^ (-990 : ℝ)) ∧ ∀ (F : Primitives E) T N (C : Finset Party) (t : Task)
  (I : Finset Attempt) msg, #C < T → T ≤ #t.signers → N ≤ 128 → (∀ j ∈ t.signers, j.val < N) → I.Nonempty → (∀ a ∈ I, t.Has a) →
  0 < (fromKeys dealer F T N Opens (Adaptive.Strong.Control.validExcused F T N msg)).chance (unmoved F T N fun y => do
    let σ ← Adaptive.Control.lifted F T N (Live.firstRounds F T N y.1.pk t I msg >>= Live.lastRound F T N y.1.pk t)
    let r ← Adaptive.Control.falls F T N C.toList
    pure (σ, ∀ j ∈ C, (r j).isSome))
/-- The probe of AfterSpec, which gives its signature twice. -/
def probe {E : Evaluator} (F : Primitives E) (T N : ℕ) (d : Change) (i j : Party) (f : Forgery types) :
    Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig) :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .ask (.inl (.inl (.corrupt i))) fun _ => .ask (.inr ()) fun _ => .ask (.inl (.inr d)) fun _ => .layer univ (fun view =>
      call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (d.keys (min i j, max i j), .gate (min i j) (max i j) view j))))))
      (.ret (f, f.sig))⟩
/-- It meets the counts of ByHashes with one call in superposition and three other moves, and not with no slot. With a long
response all advantages in its bound are 0, that against MSIS among them. -/
def Probed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N d i j (f : Forgery types), let B := probe F T N d i j f
  B.Caps (isOracle F T N) 1 1 1 0 ∧ ¬ B.Caps (isOracle F T N) 1 0 1 0 ∧ (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) 3) ∧
  (¬ Common.size (centred f.sig.z) < 524288 - 196 → ∀ (q l h M : ℕ) ε, let c := calls (q + (h + 11)) M; let D := l * q + c
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) B.shadow q l h M ε = D * c / 2 ^ 379 + Adaptive.Steady.bound D ε 0 0 0)
/-- Asks for a corruption, makes the choice and the change d, and calls the first oracle of the expansion on all seeds. -/
def seeker {E : Evaluator} (F : Primitives E) (T N : ℕ) (d : Change) (i : Party) (f : Forgery types) :
    Quantum.Attacker (Given E) (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) (Forgery types × Sig) :=
  ⟨{ X := Key, V := Key × Digest, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 128 else 0, fun _ =>
    .ask (.inl (.inl (.inl (.corrupt i)))) fun _ => .ask (.inl (.inr ())) fun _ => .ask (.inl (.inl (.inr d))) fun _ =>
      .layer univ (fun ξ => call (Sum.inr (Expand.seed ξ))) (.ret (f, f.sig))⟩
/-- It meets the counts on seeds with one call in superposition and three other moves. With a long response all advantages in
its bound by hashes are 0. -/
def Sought : Prop := ∀ (E : Evaluator) (F : Primitives E) T N d i (f : Forgery types), let B := seeker F T N d i f
  B.Caps (Sum.elim (isOracle F T N) fun _ => true) 1 1 1 0 ∧
  (∀ x, Law.Calls (Sum.elim (!isOracle F T N ·) fun _ => false) (B.shadow x) 3) ∧
  (¬ Common.size (centred f.sig.z) < 524288 - 196 → ∀ (q l h M : ℕ) ε, let c := calls (q + (h + 11)) M; let D := l * q + c
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) (unseeded B.shadow) q l h M ε =
      D * c / 2 ^ 379 + Adaptive.Steady.bound D ε 0 0 0)
/-- A program with one slot that reads the PRF under a fixed key on all views. -/
def reader {E : Evaluator} (F : Primitives E) (T N : ℕ) (a : Forgery types × Sig) :
    Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig) :=
  ⟨{ X := Digest, V := Key, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 256 else 0, fun _ =>
    .layer univ (fun view => call (Sum.inl (Sum.inl (Move.oracle (S := scheme F T N) (.inr (0, .gate 0 1 view 1)))))) (.ret a)⟩
/-- Control: it meets the counts with one call, and around it the solver of MSIS does not lift with routines that call nothing,
since its private cells count. The same holds on seeds, around the probe of KeySeed.StatementQuantum. -/
def NotFree : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (x : Forgery types × Sig), (reader F T N x).Caps (isOracle F T N) 1 1 1 0 ∧
  ∀ a q d M m, 3 ≤ M → ¬ Proof.Solver.Lifts (Solver.msis F T N) (fun _ => false) (reader F T N x) a 0 q d M m ∧
    ¬ Proof.Solver.Lifts ((privately (Given E) (Forgery types × Sig) (Reply dealer F T N)).comp (Solver.msis F T N)) (fun _ => false)
      (KeySeed.probe (Given E) (Reply dealer F T N) x) a 0 q d M m
end Graupel.Adaptive.After.More
