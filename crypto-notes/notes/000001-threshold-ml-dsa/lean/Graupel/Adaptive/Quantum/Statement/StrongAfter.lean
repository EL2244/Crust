import Graupel.Adaptive.Quantum.Statement.AfterSolvers
import Graupel.Adaptive.Quantum.Statement.StrongClaim
import Graupel.Statement.Tamper.Strong.Layers
/-! # Adaptive corruption with calls in superposition: the strong form by points after an altered dealer

The run is that of Adaptive.Keys.Statement.Game, and the goal is the one by points of StrongGame. The adversary, the premise
and the limits are those of AfterClaim and StrongClaim, and the limits of the notion are those of Tamper.Strong.Claim. The
record reads v and b from ciphertexts under the dealer's opening key at ε, in the clear at 2 ε, or not at all, where each
answered attempt excuses its point. The work of the solvers, that for MSIS among them, is that of StrongClaim. AfterMore has the form by hashes and a dealer on seeds. Not covered: the ideal key generation. -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Adaptive.Strong (Mark pointGoal planted)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper (any late shifted)
open Graupel.Tamper.Release (Test Answered Opens Clear)
open Graupel.Tamper.Strong (keysAt)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

/-! ## The game -/
/-- The chance that A makes a choice and a change that leaves all errors short, and then reaches the goal. The record notes
no commitment hash. -/
def success (test : Test E) (win : List Mark → Goal (scheme F T N) α) (A : Given E → Prog (Call S F T N) (Reply S F T N) α) : ℝ :=
  (Env.random Query.law).Pr do
    let y ← opening F T N
    let r ← (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩
    (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$> win (r.2.record.map (·, none)) r.1 r.2.g
def forge (test : Test E) := success (S := S) F T N test (pointGoal F T N)

/-! ## The layers -/
variable (S) in
/-- A call of the hash of FIPS 204. -/
def hash (y : Bytes) : Prog (Call S F T N) (Reply S F T N) Out := call (R := Reply S F T N) (.inl (.inl (.oracle (.inl (.H y)))))
section
variable (S) (n : ℕ)
/-- The first layers of Tamper.Strong.Course keep the valid signatures among the first n, and pack them. -/
def sifting : Layer (Given E) (Reply S F T N) Many (Given E) (Reply S F T N) Many := let L := Tamper.Strong.sifting E (hash S F T N) n
  ⟨PK, L.Z, L.V, L.ν, fun i => pure (i, i.1.pk), L.host, L.last⟩
def packing : Layer (Given E) (Reply S F T N) Many (Given E) (Reply S F T N) (Forgery types) :=
  let L := Tamper.Strong.packing E (hash S F T N) n
  ⟨PK, L.Z, L.V, L.ν, fun i => pure (i, i.1.pk), L.host, L.last⟩
def sorted := (sifting S F T N n).comp (packing S F T N n)
end
variable (S) in
/-- The reduction to MSIS plays the game on the given matrix, and ends as that of StrongLayers. -/
def toMsis (n : ℕ) : Layer (Given E) (Reply S F T N) Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × Play F T N
  Z := Query
  V := Query.Ans
  ν := Query.law
  first a := do
    let κ ← (keysAt a.1).via fun z => planted a (.inl z)
    let c ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    pure ((fill 0 κ.table, fun _ => none), a, ⟨false, false, κ,
      ⟨⟨κ.table, []⟩, fun i => (⟨Release.dealt F T N κ c K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> (answer S F T N Opens x s.2).via (planted s.1)
  last a s := (Adaptive.Strong.toMsis F T N n).last a (s.1, s.2.g)
/-- The solvers on the table move the seed and Γ at the change. -/
def toOpening := later Adaptive.Strong.toOpening fun d s => (((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
def toCircular := later Adaptive.Strong.toCircular fun d s => (((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
variable (D : Drift S)
/-- The solvers of the generator and of the lock take the new Γ at the change. -/
def toBlocks := late Adaptive.Strong.toBlocks Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (D.move d s.1.1.1)
def toLock := late Adaptive.Strong.toLock Signer.Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (D.move d s.1.1)
namespace Solver
variable (n : ℕ)
/-- The reductions as single layers. The key-only forger is the static one after a tampered key generation. -/
def msis := (sifting dealer F T N n).comp (toMsis dealer F T N n)
def collision := (sorted dealer F T N n).comp (toCollision dealer F T N)
def opening := ((sorted dealer F T N n).comp (Steady.Solver.central dealer F T N)).comp toOpening
def circular := ((sorted dealer F T N n).comp (Steady.Solver.central dealer F T N)).comp toCircular
def generator := ((sorted dealer F T N n).comp (Steady.Solver.tableless dealt F T N)).comp (toBlocks dealt)
def lock (m : Fin 5) := (((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N)).comp (toLock dealt)).comp
  (Centre.reduction (Sign.setup caps engine) m)
def forger := (((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N)).comp (toStatic dealt)).comp
  (Tamper.Strong.toForger dealt.offset)
end Solver

/-! ## The claims -/
/-- A quantum program that alters the dealer's output and lists signatures. -/
abbrev Lister := Quantum.Attacker (Given E) (Call dealer F T N) (Reply dealer F T N) Many
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
set_option exponentiation.threshold 500 in
/-- The bound on the advantages of these layers, with x for the generator's term and y for the forger's chance. -/
def limit (n : ℕ) (A : Given E → Prog (Call dealer F T N) (Reply dealer F T N) Many) (D ε : ℝ) : ℝ :=
  World.rom.msis65 ((Solver.msis F T N n).run A) + Adaptive.Steady.bound D ε (Graupel.collision F ((Solver.collision F T N n).run A ()))
    (advantage openingLwe ((Solver.opening F T N n).run A ()) + advantage Graupel.circular ((Solver.circular F T N n).run A ()) +
      x ((Solver.generator F T N n).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N n m).run A ()))
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N n).run A))
/-- The three counts, for lists of at most n signatures. -/
def BoundsWith : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (B : Lister F T N) ε q d h M n, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε →
  Tamper.Correct E ε → B.Caps (isOracle F T N) 1 q d h →
  (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow i)) →
  let bound := limit F T N x y n B.shadow (d * q + calls (q + (h + 11 * n)) M)
  forge F T N Answered B.shadow ≤ bound ε ∧ forge F T N Opens B.shadow ≤ bound ε ∧ forge F T N Clear B.shadow ≤ bound (2 * ε)
/-- The bounds with the generator's own term and key-only forgery. -/
def Altered : Prop := BoundsWith (advantage Graupel.generator) (World.rom.nma65 true)
/-- The generator's term stays or gives way to LWE, and key-only forgery stays or gives way to MLWE and SelfTargetMSIS. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, BoundsWith x y
set_option exponentiation.threshold 500 in
/-- Named quantum programs play these layers, with the counts of Adaptive.Strong.Lifted. The forger's own calls of the hash have
no count of their own. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (B : Lister F T N) (q d h M n : ℕ), 1 ≤ T → T ≤ N → N ≤ 128 →
  B.Caps (isOracle F T N) 1 q d h → (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) → let own := Adaptive.Steady.Solver.own M + 22 * n
  let Row {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Reply dealer F T N) Many I R β) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (own + k * h) m
  Row (Solver.msis F T N n) false 1 0 ∧ Row (Solver.collision F T N n) false 1 0 ∧ Row (Solver.opening F T N n) false 2 1 ∧
  Row (Solver.circular F T N n) false 2 1 ∧ Row (Solver.generator F T N n) false 2 (2 ^ 64) ∧
  (∀ m, Row (Solver.lock F T N n m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Solver.forger F T N n) true 2 0 ∧
  (∀ a k m, (capped (served (Solver.forger F T N n) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (Solver.forger F T N n) (Solver.generator F T N n) B q d (own + 2 * h)
end Graupel.Adaptive.After.Strong
