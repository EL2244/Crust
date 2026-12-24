import Graupel.Adaptive.Quantum.Statement.SeededStandard
import Graupel.Adaptive.Quantum.Statement.StrongAfter
/-! # After an altered dealer: the strong form by hashes, and a dealer on seeds

The game in three stages is written from the dealer's keys on, with a record that also notes the commitment hash of each
entry. So the goal by hashes of StrongGame applies: a valid signature whose hash no released attempt picked, or two different
valid signatures with one hash. By answered attempts, a rejected or falsely reported attempt excuses its hash too. A win
counts only if all rows have short errors after the change. The keys can also come from seeds, in the model of Graupel/KeySeed.

The premises, limits and uncounted work are those of AfterClaim, AfterSolvers, StrongClaim, StrongAfter and StrongMore. By
hashes the bound adds D c / 2 ^ 379, and with or without seeds it is void from 2 ^ 169 calls at depth 2 ^ 40, from 2 ^ 157 at
depth 2 ^ 64 and from 2 ^ 188.5 classical calls. On seeds the root form may cost an advantage a factor 2, and the plain bounds
and that by points are void from d q = 2 ^ 248. The figures are those of Seeded and StrongMore, at 128 seeds. They need about
70 seeds or more at the proved rate (2 ^ (-127.8) at 64), and the claims are trivial with no seed and from 2 ^ 127 seeds (all
computed). Each layer runs once the shadow, which is no feasible program, and Lifted and SeededLifted name the quantum
programs. Not covered: the ideal key generation and the reference dealer's seed. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). -/
noncomputable section
namespace Graupel.Adaptive.After.More
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof KeySeed
open Common (Layer Nothing)
open Graupel.Adaptive.Strong (Mark hashAt pointGoal hashGoal plainGoal)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Test Answered Opens Clear)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-! ## The game -/
variable (S) in
/-- The game with the test and the goal win, from the keys on. A win needs a change that leaves all errors short. -/
def fromKeys (test : Test E) (win : List Mark → Goal (scheme F T N) α) : Keyed Query.Ans (Reply S F T N) (Given E) α where
  σ := Play F T N × List Mark
  ν := Query.law
  up z := call (R := Query.Ans) (.inl z)
  start κ := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    pure ((fill 0 κ.table, fun _ => none),
      ⟨false, false, κ, ⟨⟨κ.table, []⟩, fun i => (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, []⟩, [])
  answer x s := (fun r => (r.1, r.2, ((r.2.record.take (r.2.record.length - s.1.record.length)).map
    fun e => (e, hashAt (s.1.g.state e.1).1 e.2.1 e.2.2.1.attempt)) ++ s.2)) <$> answer S F T N test x s.1
  win a s := (fun won => s.1.changed ∧ Short s.1.κ ∧ won) <$> win s.2 a s.1.g
/-- Plain forgery at the opening or at the last message, as a goal that does not read the record. -/
def momentGoal (m : Moment) (_ : List Mark) : Goal (scheme F T N) (Forgery types) := (model F T N).forged 4 (Unsigned F T N m)
/-- These are the games of Keys.Statement.Game and StrongAfter. -/
def Tied : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N test,
  (∀ A, (∀ m, (fromKeys S F T N test (momentGoal F T N m)).chance A = forge S F T N m A) ∧
    (fromKeys S F T N test (plainGoal F T N)).chance A = forgeBy S F T N test A) ∧
  ∀ A, (fromKeys S F T N test (pointGoal F T N)).chance A = Strong.forge F T N test A

/-! ## The form by hashes -/
/-- A layer that passes every call on and lists the first signature alone, or both. -/
def listing (both : Bool) : Layer (Given E) (Reply dealer F T N) (Forgery types × Sig) (Given E) (Reply dealer F T N) Many :=
  ⟨Unit, Empty, Nothing, fun e => e.elim, fun i => pure (i, ()), fun x u => (·, u) <$> call (R := Two (Reply dealer F T N) Nothing) (Sum.inl x),
    fun y _ => pure (y.1.origin, y.1.msg, if both then [y.1.sig, y.2] else [y.1.sig])⟩
namespace Solver
/-- The reductions of StrongAfter on the first signature, and that to MSIS on both. -/
def msis := (listing F T N true).comp (Strong.toMsis dealer F T N 2)
def collision := (listing F T N false).comp (Strong.Solver.collision F T N 1)
def opening := (listing F T N false).comp (Strong.Solver.opening F T N 1)
def circular := (listing F T N false).comp (Strong.Solver.circular F T N 1)
def generator := (listing F T N false).comp (Strong.Solver.generator F T N 1)
def lock (m : Fin 5) := (listing F T N false).comp (Strong.Solver.lock F T N 1 m)
def forger := (listing F T N false).comp (Strong.Solver.forger F T N 1)
end Solver
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
set_option exponentiation.threshold 500 in
/-- The bound by hashes, with x for the generator's term and y for the forger's chance. -/
def limit (A : Given E → Prog (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig)) (q d h M : ℕ) (ε : ℝ) : ℝ :=
  let c := calls (q + (h + 11)) M; let D := d * q + c
  World.rom.msis65 ((Solver.msis F T N).run A) + D * c / 2 ^ 379 +
    Adaptive.Steady.bound D ε (Graupel.collision F ((Solver.collision F T N).run A ()))
      (advantage openingLwe ((Solver.opening F T N).run A ()) + advantage Graupel.circular ((Solver.circular F T N).run A ()) +
        x ((Solver.generator F T N).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N m).run A ()))
      (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N).run A))
/-- The three counts by hashes. The generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE
and SelfTargetMSIS. -/
def ByHashes : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (E : Evaluator) (F : Primitives E) T N
  (B : Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig)) ε q d h M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Tamper.Correct E ε → B.Caps (isOracle F T N) 1 q d h →
  (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) →
  let chance (test : Test E) := (fromKeys dealer F T N test (hashGoal F T N)).chance B.shadow; let bound := limit F T N x y B.shadow q d h M
  chance Answered ≤ bound ε ∧ chance Opens ≤ bound ε ∧ chance Clear ≤ bound (2 * ε)
set_option exponentiation.threshold 500 in
/-- Named quantum programs play these layers, with the counts of After.Strong.Lifted for a list of one. Their oracles and those of
the further solvers have a code. The forger's own calls of the hash have no count of their own. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N
  (B : Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) (Forgery types × Sig)) (q d h M : ℕ), 1 ≤ T → T ≤ N → N ≤ 128 →
  B.Caps (isOracle F T N) 1 q d h → (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) → let own := Adaptive.Steady.Solver.own M + 22
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Reply dealer F T N) (Forgery types × Sig) I R β) (o : Bool) (k m : ℕ) : Prop :=
    Coded (Two R L.V) (Proof.Solver.oracles fun _ => o) ∧ ∀ a, Lifts L (fun _ => o) B a k q d (own + k * h) m
  Row (Solver.msis F T N) false 1 0 ∧ Row (Solver.collision F T N) false 1 0 ∧ Row (Solver.opening F T N) false 2 1 ∧
  Row (Solver.circular F T N) false 2 1 ∧ Row (Solver.generator F T N) false 2 (2 ^ 64) ∧
  (∀ m, Row (Solver.lock F T N m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Solver.forger F T N) true 2 0 ∧
  (∀ a k m, (capped (served (Solver.forger F T N) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (Solver.forger F T N) (Solver.generator F T N) B q d (own + 2 * h) ∧
  Coded (Two Standard.Hash ((Solver.forger F T N).comp Standard.toMlwe).V) (Proof.Solver.oracles fun _ => true) ∧
  Coded (Two Standard.Hash ((Solver.forger F T N).comp Standard.toStmsis).V) (Proof.Solver.oracles fun _ => true) ∧
  ∀ r, Coded (Two Standard.Samples ((Solver.generator F T N).comp (Standard.toLwe r)).V) (Proof.Solver.oracles fun _ => false)

/-! ## A dealer on seeds -/
/-- One statement for all quantum adversaries that alter the dealer's output and call the two oracles of the expansion. -/
def Seeding (α : Type) (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ),
    Quantum.Attacker (Given E) (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) α → ℝ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N B ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Tamper.Correct E ε → B.Caps (Sum.elim (isOracle F T N) fun _ => true) 1 q d h →
    (∀ x, Law.Calls (Sum.elim (!isOracle F T N ·) fun _ => false) (B.shadow x) M) → p E F T N B ε q d h M
/-- The tests of the record, each with the multiple of ε that its count costs. -/
def tests : List ((∀ {E : Evaluator}, Test E) × ℝ) := [(Answered, 1), (Opens, 1), (Clear, 2)]
/-- The plain bound of Steady.BoundsWith after the dealer, with x for the generator's term and y for the forger's chance. -/
def plain (A : Adversary dealer F T N) (rel : Bool) (ε : ℝ) (q d h M : ℕ) : ℝ := let B := Steady.central F T N A
  Adaptive.Steady.bound (d * q + calls (q + h) M) ε (advCollision F T N A)
    (Dealt.table rel B + x ((Steady.Solver.generator dealt F T N rel).run A ()) + advLock rel dealt B)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Steady.Solver.forger dealt F T N rel).run A))
/-- With at most k seeds, the plain bounds and both strong bounds are raised as in Steady.Seeded, with the two terms kept or
replaced. -/
def Seeded : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (k : ℕ), ∀ t ∈ tests,
  (Seeding (Forgery types) fun _ F T N B ε q d h M =>
    let bound (rel : Bool) (ε : ℝ) := raised q d h k (plain F T N x y (unseeded B.shadow) rel ε q d h M)
    (fromKeys dealer F T N t.1 (momentGoal F T N .opened)).seeded k B.shadow ≤ bound false ε ∧
    (fromKeys dealer F T N t.1 (momentGoal F T N .answered)).seeded k B.shadow ≤ bound true ε ∧
    (fromKeys dealer F T N t.1 (plainGoal F T N)).seeded k B.shadow ≤ bound true (t.2 * ε)) ∧
  (Seeding Many fun _ F T N B ε q d h M => ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (B.shadow i)) →
    (fromKeys dealer F T N t.1 (pointGoal F T N)).seeded k B.shadow ≤
      raised q d h k (Strong.limit F T N x y n (unseeded B.shadow) (d * q + calls (q + (h + 11 * n)) M) (t.2 * ε))) ∧
  Seeding (Forgery types × Sig) fun _ F T N B ε q d h M => (fromKeys dealer F T N t.1 (hashGoal F T N)).seeded k B.shadow ≤
    raised q d h k (limit F T N x y (unseeded B.shadow) q d h M (t.2 * ε))
/-- Below the layer U that keeps the two oracles, the layer L runs as on the adversary for direct draws, its oracles have a
code, and a named quantum program plays it. -/
def Kept (B : Quantum.Attacker (Given E) (Call dealer F T N ⊕ Expand) (Two (Reply dealer F T N) Expand.Ans) α) (q d h own : ℕ)
    {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Reply dealer F T N) α I R β) (o : Bool) (k m : ℕ) : Prop :=
  let U := privately (Given E) α (Reply dealer F T N)
  (∀ i, Alike ((U.comp L).run B.shadow i) (L.run (unseeded B.shadow) i)) ∧ Coded (Two R (U.comp L).V) (Proof.Solver.oracles fun _ => o) ∧
    ∀ a, Lifts (U.comp L) (fun _ => o) B a k q d (own + k * h) m
set_option exponentiation.threshold 500 in
/-- This holds for each reduction of the three forms, and the further solvers are named as in SeededStandard. The forger's calls
of the hash have no count of their own. -/
def SeededLifted : Prop :=
  (Seeding (Forgery types) fun _ F T N B _ q d h M => ∀ rel, let Row := @Kept _ F T N _ B q d h (Adaptive.Steady.Solver.own M)
    Row (toCollision dealer F T N) false 1 0 ∧ Row ((Steady.Solver.central dealer F T N).comp (Dealt.toOpening rel)) false 2 1 ∧
    Row ((Steady.Solver.central dealer F T N).comp (Dealt.toCircular rel)) false 2 1 ∧
    Row (Steady.Solver.generator dealt F T N rel) false 2 (2 ^ 64) ∧
    (∀ m, Row (Steady.Solver.lock dealt F T N rel m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Steady.Solver.forger dealt F T N rel) true 2 0 ∧
    Adaptive.Seeds.Ends B q d (Adaptive.Steady.Solver.own M + 2 * h) (Steady.Solver.forger dealt F T N rel) (Steady.Solver.generator dealt F T N rel)) ∧
  (Seeding Many fun _ F T N B _ q d h M => ∀ n, let Row := @Kept _ F T N _ B q d h (Adaptive.Steady.Solver.own M + 22 * n)
    Row (Strong.Solver.msis F T N n) false 1 0 ∧ Row (Strong.Solver.collision F T N n) false 1 0 ∧
    Row (Strong.Solver.opening F T N n) false 2 1 ∧ Row (Strong.Solver.circular F T N n) false 2 1 ∧
    Row (Strong.Solver.generator F T N n) false 2 (2 ^ 64) ∧ (∀ m, Row (Strong.Solver.lock F T N n m) false 2 (2 ^ 60 * 768 * 64)) ∧
    Row (Strong.Solver.forger F T N n) true 2 0 ∧
    Adaptive.Seeds.Ends B q d (Adaptive.Steady.Solver.own M + 22 * n + 2 * h) (Strong.Solver.forger F T N n) (Strong.Solver.generator F T N n)) ∧
  Seeding (Forgery types × Sig) fun _ F T N B _ q d h M => let Row := @Kept _ F T N _ B q d h (Adaptive.Steady.Solver.own M + 22)
    Row (Solver.msis F T N) false 1 0 ∧ Row (Solver.collision F T N) false 1 0 ∧ Row (Solver.opening F T N) false 2 1 ∧
    Row (Solver.circular F T N) false 2 1 ∧ Row (Solver.generator F T N) false 2 (2 ^ 64) ∧
    (∀ m, Row (Solver.lock F T N m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Solver.forger F T N) true 2 0 ∧
    Adaptive.Seeds.Ends B q d (Adaptive.Steady.Solver.own M + 22 + 2 * h) (Solver.forger F T N) (Solver.generator F T N)
end Graupel.Adaptive.After.More
