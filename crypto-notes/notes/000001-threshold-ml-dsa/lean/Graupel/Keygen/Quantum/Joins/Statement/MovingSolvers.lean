import Graupel.Keygen.Quantum.Joins.Statement.Resharing
/-! # Graupel with no dealer, across resharing: the solvers as quantum programs

The step to the game after the ideal key generation and the solver that clash names are written as layers, and each solver in the bounds of
Resharing is a named quantum program behind the reduction from all rounds. The solver of clash has a row of its own, in the form of Is. The rows have the form of Lifted, StandardSolvers and Rows in
IdealKeygen.Resharing.Costs, with the limits that this file lists. The half of each row on the usual model of queries needs a finite
code for the answers of all oracles. Coded gives it for the reduction, and no claim here for the solvers behind it. Calls are counted, and work is not. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Moving
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal Generated.onReal)
open Proof.Solver (capped served)
open Program.Quantum (Counts)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (Λ : Links.Tools) (c : Count) {α : Type}
  (win : Win E L kem α) (out : α → α)

/-! ## Two layers -/
/-- The answers of the step, for the input y. -/
def relaying (y : Reshare.Given (rehashed F)) (x : Keygen.Joins.Ideal.Call ((game F C Λ c win out).over weights))
    (v : Turns.Keys.Stage × Finset Party) : Reshare.Joins.Moves F (x.Ans × Turns.Keys.Stage × Finset Party) :=
  (back F C Λ c win out x).serve (Reshare.Joins.relay F C Λ c win out (spread y.1.1.ρ y.1.1.seed) y.1.1.seed
    (y.1.2, fun m => (y.2 m).map fun z => bare z.2.1)) v
/-- The steps of lowered. -/
def staging : Layer Table (Keygen.Joins.Ideal.Call.Ans ((game F C Λ c win out).over weights)) α
    (Reshare.Given (rehashed F)) (AfterKeygen.Reply (rehashed F)) α :=
  hosted pure (fun y => IdealKeygen.seeded (spread y.1.1.ρ y.1.1.seed) y.1.1) (relaying F C Λ c win out) (.choosing, ∅) fun r => out r.1
/-- The steps of the solver that clash names. -/
def clashing : Layer Table (Keygen.Joins.Ideal.Call.Ans ((game F C Λ c win out).over weights)) α Unit Reshare.Oracles.Ans
    (((Λ.Name ⊕ Digest × (Λ.Past ⊕ Links.Part)) ⊕ Digest × ByParty Values) × ((Λ.Name ⊕ Digest × (Λ.Past ⊕ Links.Part)) ⊕ Digest × ByParty Values)) :=
  let G := game F C Λ c win out; let up (z : Oracle) : Prog Reshare.Oracles Reshare.Oracles.Ans z.Ans := call (Sum.inl z)
  coded {
    σ := (Party × Party → Key) × Keygen.Joins.Ideal.Stage Λ.Hist × G.S
    first _ := do
      let κ ← (IdealKeygen.tiedKeys seeds).via up; let K ← sample (unif (Party × Party → Key))
      pure (IdealKeygen.fill 0 κ.table, K, .choosing κ, G.init)
    host x u := (fun r => (r.1, u.1, r.2)) <$>
      (forth F C Λ c win out x).serve (Keygen.Joins.Ideal.answer (L.t 0) (L.n 0) (bad C 0) G up u.1) u.2
    last _ u := pure <| match u.2.1, u.2.2 with
      | .storing _ d _, .inr b => (.inl (Channels.lastInput Λ.hash d.origin.1 d.origin.2),
          .inr ((b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = Λ.digest d.origin).getD (0, fun _ => none)))
      | _, _ => (.inr (0, fun _ => none), .inr (0, fun _ => none)) }
/-- **Both layers pass calls.** The first is the code of lowered, the run of the second has the advantage clash, and a move of the later game
costs 8,960 calls at most. The goal of plain forgery costs four, and the goal by points runs the parties' picks again from the log. -/
def Layered : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C Λ,
  (∀ (α : Type) (win : Win E L kem α) out, let o := Keygen.Joins.Ideal.isOracle ((game F C Λ c win out).over weights)
    Is (staging F C Λ c win out) lowered o (AfterKeygen.isOracle _) 0 0 1 ∧ Passes (clashing F C Λ c win out) o (fun _ => true) 0 8960 0 ∧
    ∀ B, clash B = Common.collision (.random Reshare.Oracles.dist)
      (fun y => pure (Sum.elim Λ.hash (fun x : Digest × ByParty Values => F.hash (.inr (.handle x.1 x.2))) y)) ((clashing F C Λ c win out).run B ())) ∧
  Paced (game F C Λ c plainGoal id) weights 8960 4 ∧ ∀ n, Paced (game F C Λ c pointGoal (Keygen.Joins.first n)) weights 8960 (7 * n + 2)

/-! ## The rows -/
section
variable {F} {I Q β γ : Type} {R : Q → Type} (D : Layer I R β (Reshare.Given F) (AfterKeygen.Reply F) γ) (𝒜 : _root_.Quantum.Attacker I Q R β)
  (q d h n : ℕ)
/-- The solver P behind D is a named quantum program on the registers of 𝒜. A routine makes two calls at most, the solver makes at most n
classical calls of its own, and it calls its challenger at most m times. -/
def Row {I' Q' δ : Type} {R' : Q' → Type} (P : Layer (Reshare.Given F) (AfterKeygen.Reply F) γ I' R' δ) (o : Bool) (m : ℕ) : Prop :=
  ∀ a, Proof.Solver.Lifts (D.comp P) (fun _ => o) 𝒜 a 2 q d (n + 2 * h) m
/-- At most one call of the forger's routine goes to the hash of its problem, and the solvers of LWE, MLWE and SelfTargetMSIS are named. -/
def Ends (f : Layer (Reshare.Given F) (AfterKeygen.Reply F) γ Standard.Instance Standard.Hash (Bytes × Sig))
    (g : Layer (Reshare.Given F) (AfterKeygen.Reply F) γ Unit (fun _ : Unit => Streams × PlainBlock) Bool) : Prop :=
  (∀ a k m, (capped (served (D.comp f) 𝒜) (fun _ => true) a k m).Meets (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (D.comp f) (D.comp g) 𝒜 q d (n + 2 * h)
end
/-- The property p holds behind the reduction from all rounds, for each guess of the session and each adversary with M moves. The run of this
reduction is the adversary that the bound names. -/
def Behind (p : ∀ {I Q : Type} {R : Q → Type}, Layer I R α (Reshare.Given (rehashed F)) (AfterKeygen.Reply (rehashed F)) α →
    _root_.Quantum.Attacker I Q R α → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ R (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) loads Q l n (K₀ : Type) (κ : Channels.Capsule K₀) (σ : Channels.Slots)
    [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G g (𝒜 : Attacker loads (game F C J.late c win out) weights Q κ σ) q d h M,
  let D := (Layers.guessed loads (game F C J.late c win out) weights Q l n party G g).comp (staging F C J.late c win out)
  Counts 𝒜 mark q d h M → D.run 𝒜.shadow = lowered (guessed l n (left party G 𝒜.shadow) g) ∧ p D 𝒜 q d h M
/-- **The solver of clash behind the reduction from all rounds.** A routine makes five private calls at most and then one call below, and a move
costs 2 ^ 24.1 calls. The solver also draws from the sampler that the adversary names. -/
def Clashes : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (α : Type) (win : Win E L kem α) out R
  (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) loads Q l n (K₀ : Type) (κ : Channels.Capsule K₀) (σ : Channels.Slots)
  [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G g, let S := clashing F C J.late c win out
  Is ((Layers.guessed loads (game F C J.late c win out) weights Q l n party G g).comp S)
    (fun A : Adversary J loads (game F C J.late c win out) weights Q κ σ => S.run (guessed l n (left party G A) g)) mark (fun _ => true) 5
    (2 ^ 23 + 1025 * 8960) 0
/-- **The solvers for plain forgery.** At 2 ^ 64 moves each makes about 2 ^ 98 classical calls of its own. -/
def Solvers : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C, let F' := rehashed F
  Behind F C c plainGoal id fun D 𝒜 q d h M => let n := 2 ^ 34 * (M + 2)
  Row D 𝒜 q d h n (AfterKeygen.toCollision F' C) false 0 ∧ Row D 𝒜 q d h n (AfterKeygen.Solver.capsules F' C) false (2 ^ 9 * (M + 3)) ∧
  (∀ level, Row D 𝒜 q d h n (AfterKeygen.Solver.prf F' C level) false (2 ^ 14 * (M + 3))) ∧
  (∀ s j, Row D 𝒜 q d h n (AfterKeygen.cca F' C s j) false (2 ^ 40)) ∧
  Row D 𝒜 q d h n (AfterKeygen.Solver.opening F' C) false 1 ∧ Row D 𝒜 q d h n (AfterKeygen.Solver.circular F' C) false 1 ∧
  Row D 𝒜 q d h n (AfterKeygen.Solver.generator F' C) false (2 ^ 64) ∧
  (∀ m, Row D 𝒜 q d h n (AfterKeygen.Solver.lock F' C m) false (2 ^ 60 * 768 * 64)) ∧
  Row D 𝒜 q d h n (AfterKeygen.Solver.forger F' C) true 0 ∧
  Ends D 𝒜 q d h n (AfterKeygen.Solver.forger F' C) (AfterKeygen.Solver.generator F' C)
/-- **The solvers for lists of k signatures, by points.** -/
def ListSolvers : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C k, let S := Generated.onReal (rehashed F) C k
  Behind F C c pointGoal (Keygen.Joins.first k) fun D 𝒜 q d h M => let n := 2 ^ 34 * (M + 2) + 22 * k
  Row D 𝒜 q d h n S.msis false 0 ∧ Row D 𝒜 q d h n S.collision false 0 ∧ Row D 𝒜 q d h n (S.capsules C) false (2 ^ 9 * (M + 3)) ∧
  (∀ level, Row D 𝒜 q d h n (S.prf C level) false (2 ^ 14 * (M + 3))) ∧ (∀ s j, Row D 𝒜 q d h n (S.cca C s j) false (2 ^ 40)) ∧
  Row D 𝒜 q d h n S.opening false 1 ∧ Row D 𝒜 q d h n S.circular false 1 ∧ Row D 𝒜 q d h n S.generator false (2 ^ 64) ∧
  (∀ m, Row D 𝒜 q d h n (S.lock m) false (2 ^ 60 * 768 * 64)) ∧ Row D 𝒜 q d h n S.forger true 0 ∧ Ends D 𝒜 q d h n S.forger S.generator
end Graupel.Keygen.Quantum.Joins.Moving
