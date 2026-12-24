import Graupel.Adaptive.Keys.Statement.Clear
import Graupel.Adaptive.Quantum.Statement.Seeded
import Graupel.Adaptive.Quantum.Statement.StrongClaim
/-! # The counts at a release under adaptive corruption: in the clear, and for a dealer on seeds

The games at a release are written from the dealer's keys on, so that the record can read v and b in the clear, by the test
of Release.Clear, and the keys can come from seeds, in the model of Graupel/KeySeed. The count in the clear costs ε once
more, and no claim gives it at one ε. With the figures of Claim it is 2 ^ (-129.8) at 2 ^ 64 calls in depth 2 ^ 40. The bounds on seeds are
raised as in Seeded, within its limits. On ciphertexts, plain or by points, they have its figures. In the clear they are
2 ^ (-129.8) at these counts. By hashes they are 2 ^ (-80.1) and 2 ^ (-56.1) at 2 ^ 128 calls in depth 2 ^ 40 and 2 ^ 64, and
void from 2 ^ 169 and 2 ^ 157 calls and from 2 ^ 188.5 classical calls. The figures need about 70 seeds or more (all computed). SeededStandard takes the bounds on seeds to MLWE, SelfTargetMSIS and LWE,
and AfterMore joins seeds after tampering. -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof KeySeed
open Common (Layer)
open Graupel.Proof.Solver (Lifts oracles)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- The game with the goal win, from the keys on. The record reads ciphertexts, or the keys in the clear. -/
def fromKeys (clear : Bool) (win : List Mark → Goal (scheme F T N) α) : Keyed Query.Ans (Moves F T N) (Given E) α where
  σ := Keys × Config (scheme F T N) × List Mark
  ν := Query.law
  up z := call (R := Query.Ans) (.inl z)
  start κ := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    pure ((κ.table, fun _ => none), κ, ⟨⟨κ.table, []⟩, fun i => (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, [])
  answer x s := (fun r => (r.1, s.1, r.2, ((if clear then After.entries F T N Tamper.Release.Clear s.1 s.2.1 x r.1 else entries F T N s.2.1 x r.1).map
    fun e => (e, hashAt (s.2.1.state e.1).1 e.2.1 e.2.2.1.attempt)) ++ s.2.2)) <$> (model F T N).answer x s.2.1
  win a s := win s.2.2 a s.2.1
/-- Plain forgery at a release, as a goal on this record. -/
def plainGoal (l : List Mark) : Goal (scheme F T N) (Forgery types) :=
  (model F T N).forged 4 fun w f => ∀ y z, (model F T N).New w (Released F T N (l.map (·.1)) w y z) true 4 f
/-- These are the games of StrongGame, Adaptive.Game and Keys.Statement.Clear, and the test in the clear moves each chance by
ε at most. -/
def Tied : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  (∀ A, (fromKeys F T N false (plainGoal F T N)).chance A = forgeUnreleased F T N A ∧
    (fromKeys F T N true (plainGoal F T N)).chance A = forgeClear F T N A) ∧
  ∀ (α : Type) (win : List Mark → Goal (scheme F T N) α) A, (fromKeys F T N false win).chance A = success F T N win A ∧
    ∀ ε, 1 ≤ T → 0 ≤ ε → E.Correct ε → |(fromKeys F T N true win).chance A - success F T N win A| ≤ ε
/-- The strong bounds in the clear. -/
def InClear : Prop :=
  (Always Many fun _ F T N B ε q d h M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
    (fromKeys F T N true (pointGoal F T N)).chance B.shadow ≤ World.rom.msis65 ((msis F T N n).run B.shadow) +
      limit F T N ((sorted F T N n).run B.shadow) (d * q + calls (q + (h + 11 * n)) M) (2 * ε)) ∧
  Always (Forgery types × Sig) fun _ F T N B ε q d h M => let c := calls (q + (h + 7)) M; let D := d * q + c
    (fromKeys F T N true (hashGoal F T N)).chance B.shadow ≤ World.rom.msis65 ((msisBoth F T N).run B.shadow) + D * c / 2 ^ 379 +
      limit F T N ((alone F T N).run B.shadow) D (2 * ε)
/-- The same on the named layers, with the two terms kept or replaced as in FromStandard. -/
def ClearFromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  (Always Many fun _ F T N B ε q d h M => ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (B.shadow i)) →
    (fromKeys F T N true (pointGoal F T N)).chance B.shadow ≤ World.rom.msis65 ((msis F T N n).run B.shadow) +
      Solver.replaced F T N (sorted F T N n) x y B.shadow (d * q + calls (q + (h + 11 * n)) M) (2 * ε)) ∧
  Always (Forgery types × Sig) fun _ F T N B ε q d h M => let c := calls (q + (h + 7)) M; let D := d * q + c
    (fromKeys F T N true (hashGoal F T N)).chance B.shadow ≤ World.rom.msis65 ((msisBoth F T N).run B.shadow) + D * c / 2 ^ 379 +
      Solver.replaced F T N (alone F T N) x y B.shadow D (2 * ε)
/-- One statement for all quantum adversaries that also call the two oracles of the expansion. -/
def Seeding (α : Type) (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ),
    Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) α → ℝ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N B ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
    (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) → p E F T N B ε q d h M
/-- With at most k seeds, the plain and the strong bounds at a release are raised, at ε on ciphertexts and at 2 ε in the clear. -/
def Seeded : Prop := ∀ (clear : Bool) (k : ℕ), let e (ε : ℝ) := if clear then 2 * ε else ε
  (Seeding (Forgery types) fun _ F T N B ε q d h M => (fromKeys F T N clear (plainGoal F T N)).seeded k B.shadow ≤
    raised q d h k (Steady.limit F T N (unseeded B.shadow) true (e ε) q d h M)) ∧
  (Seeding Many fun _ F T N B ε q d h M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) → let A := unseeded B.shadow
    (fromKeys F T N clear (pointGoal F T N)).seeded k B.shadow ≤ raised q d h k (World.rom.msis65 ((msis F T N n).run A) +
      limit F T N ((sorted F T N n).run A) (d * q + calls (q + (h + 11 * n)) M) (e ε))) ∧
  Seeding (Forgery types × Sig) fun _ F T N B ε q d h M => let A := unseeded B.shadow; let c := calls (q + (h + 7)) M; let D := d * q + c
    (fromKeys F T N clear (hashGoal F T N)).seeded k B.shadow ≤ raised q d h k (World.rom.msis65 ((msisBoth F T N).run A) +
      D * c / 2 ^ 379 + limit F T N ((alone F T N).run A) D (e ε))
set_option exponentiation.threshold 500 in
/-- Below the layer U that keeps the two oracles, each reduction of a strong form with the first layer P and the reduction S
to MSIS runs as on the adversary for direct draws, its oracles have a code, and a named quantum program plays it. -/
def Kept (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types))
    (S : Layer (Given E) (Moves F T N) α (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq))
    (B : Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) α) (q d h own : ℕ) : Prop :=
  let U := privately (Given E) α (Moves F T N)
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) α I R β) (o : Bool) (k m : ℕ) : Prop :=
    (∀ i, Alike ((U.comp L).run B.shadow i) (L.run (unseeded B.shadow) i)) ∧ Coded (Two R (U.comp L).V) (oracles fun _ => o) ∧
      ∀ a, Lifts (U.comp L) (fun _ => o) B a k q d (own + k * h) m
  Row S false 1 0 ∧ Row (Solver.collision F T N P) false 1 0 ∧ Row (Solver.opening F T N P) false 2 1 ∧
  Row (Solver.circular F T N P) false 2 1 ∧ Row (Solver.generator F T N P) false 2 (2 ^ 64) ∧
  (∀ m, Row (Solver.lock F T N P m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Solver.forger F T N P) true 2 0
/-- This holds for both strong forms. For the plain form it is Steady.SeededLifted. -/
def SeededLifted : Prop :=
  (Seeding Many fun _ F T N B _ q d h M => ∀ n, Kept F T N (sorted F T N n) (msis F T N n) B q d h (Steady.Solver.own M + 22 * n)) ∧
  Seeding (Forgery types × Sig) fun _ F T N B _ q d h M => Kept F T N (alone F T N) (msisBoth F T N) B q d h (Steady.Solver.own M + 14)
end Graupel.Adaptive.Strong
