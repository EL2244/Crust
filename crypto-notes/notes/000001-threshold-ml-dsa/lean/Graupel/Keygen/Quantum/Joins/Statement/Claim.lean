import Graupel.Keygen.Quantum.Joins.Statement.Game
import Graupel.Keygen.Quantum.Statement.Solvers
import Graupel.Keygen.Joins.Statement.Solvers
import Graupel.KeySeed.StatementQuantum
/-! # Key generation followed by any later game, against quantum adversaries

This is the claim of Claim in the folder above for the game of Graupel.Keygen.Joins.Statement.Own. The form of the bound, its assumptions and
its limits are those that these two files list. The adversary calls all random oracles in superposition, the further oracles of the later game
only through the moves that the later game marks, and the adversary's other moves are classical. One count M ≤ R bounds these moves. A store in a second session costs the root of Late once
more for each session. The bound asks for no count of the later game's calls. The solvers for the KEM, the PRF, the hash and the engine run
the later game, so their classical calls are counted only for a later game with the counts of Paced. Work is not counted. This file has one committee. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Common.Channels Whole Links _root_.Quantum _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs soundnessError)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Engine.Shared (forTrapdoor solving forCk forRk forUk forSk trapdoorTerms hidingTerms)
open Program (draw Sized)
open Program.Quantum (Counts ByBorn)
open Links.Joins (face Player Cutting many atRun)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}

/-! ## The reductions and the bound -/
/-- The calls in superposition. -/
abbrev mark : (Move (face J loads (F.over ρ) Q) J.engine ⊕ Small J.engine) ⊕ X → Bool := onBelow (Early.mark fun x => shared (.inl x))
/-- The adversary in the engine's network, over the ideal engine, and after the ideal key generation for the guess g of the session. -/
def compiled (B : Cutting J loads (F.over ρ) Q) := (Early.compiler _ _ J.engine L).run
  (Cut.guarded J.wider fun y => Prod.fst <$> (B y).serve Links.Joins.relabel fun _ => False)
def lowered (B : Cutting J loads (F.over ρ) Q) : (many J.late T N C loads (F.over ρ) Q).Adversary := Program.translate _ T N C R
  ((Engine.Shared.simulator (F := face J loads (F.over ρ) Q) (naming L (Program.setup T N C R)) (Program.rules T N C R n)).run (compiled L B))
def guessed (B : Cutting J loads (F.over ρ) Q) (g : ℕ) : Keygen.Joins.Ideal.Adversary (F.over ρ) :=
  Whole.Joins.tied T N C loads _ (simulate T N C _ (atRun g (lowered L n B)))
/-- The engine's terms around the chance x over the ideal engine, under the root for the engine's commitments and tosses. -/
def total (B : Cutting J loads (F.over ρ) Q) (q d h M : ℕ) (x : ℝ) : ℝ :=
  let ν := naming L (Program.setup T N C R); let r := Program.rules T N C R n; let P := drawn J loads F ρ Q
  (√(trapdoorTerms ν r P (compiled L B) + soundnessError n + Moulin.Engine.factor n * (hidingTerms ν r P (compiled L B) + x) +
    Tosses.Lifted.extra J.engine.plan q d h (4 * M)) + Tosses.Lifted.root J.engine.plan q d h (4 * M)) ^ 2
/-- A bound after the ideal key generation, by the counts q, d, h and M. -/
abbrev Bound {D : Type} (F : After D α) := Keygen.Joins.Ideal.Adversary F → ℕ → ℕ → ℕ → ℕ → ℝ
/-- The sum over the guesses of the session. -/
def summed (b : Bound (F.over ρ)) (B : Cutting J loads (F.over ρ) Q) (q d h M : ℕ) : ℝ := ∑ g ∈ range Q,
  raised (Ideal.checks + price (b (guessed L n B g) q d (h + 137 * M) (M + 1))) q d (h + 131 * M) M
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
/-- The program that is left once the keys are ideal. -/
def left (A : Adversary J loads F ρ Q κ σ) : Cutting J loads (F.over ρ) Q := Links.Joins.alone party G (Links.Joins.Own.passed A)
variable (J loads F ρ) in
/-- **The chance of a win lies under the terms of key generation, around the bound b**, for q calls in superposition in d layers, h classical
calls of oracles and M ≤ R other moves. The shadow of a quantum adversary with these counts meets both premises on A. -/
def Within (b : Bound (F.over ρ)) : Prop := ∀ Q L n (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) G Φ (A : Adversary J loads F ρ Q κ σ) q d h M, Sized T N C → Injective party → Acts mark q d h A → Sends mark A M →
  M ≤ R → let B := left party G A
  forgery L n party G Φ A ≤ keyTerms L n party G Φ A M + 1024 * M / 2 ^ 256 + total L n B q d h M (summed L n b B q d h M)
/-- **Each bound after the ideal key generation carries over**, if it holds for the programs that act with its counts. -/
def Carries : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (O α : Type) (RO : O → Type) (F : Later O RO J.late.Hist α) ρ
  (b : Bound (F.over ρ)), Answers F ρ → (∀ B q d h M, Acting B q d h M → Keygen.Joins.Ideal.chance T N C _ B ≤ b B q d h M) → Within J loads F ρ b

/-! ## The game and the reductions as layers -/
namespace Layers
variable (loads F ρ Q)
def reading (RX : X → Type) := (coded (code J loads F ρ Q L n RX)).comp (renamed outward)
def real := (reading loads F ρ Q L n _).comp (Solvers.keys party (OnKem.half party G) J.prf J.flat)
/-- The game. The strings of runs are its private oracles. -/
def game := ((real loads F ρ Q L n party G).comp Solvers.rooted).comp (behind (underKeys Φ.F) (fun _ => none) Prod.fst)
def finder := (reading loads F ρ Q L n _).comp <| Solvers.toClash party (OnKem.half party G) J.flat (.inr (0, 0, .stored J.late.neN.default))
  fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 then h.choose
    else (.inr closingReply, .inr closingReply)
/-- The steps of passed and of kept. -/
def kept (RX : X → Type) : Layer ((face J loads (F.over ρ) Q).I × Crs (Program.setup T N C R)) (Two (Asking (face J loads (F.over ρ) Q) J.engine) RX) α
    ((face J loads (F.over ρ) Q).I × Crs (Program.setup T N C R)) (Two (Asking (face J loads (F.over ρ) Q) J.engine) RX) α :=
  (behind Links.Joins.Own.passing ⟨.init J, fun _ => none, fun _ => False, fun _ => False⟩ Prod.fst).comp <| behind (fun
    | .inl x, b => (Links.Joins.keeping J loads (F.over ρ) Q x b).via fun z => .ask (.inl z) .ret
    | .inr z, b => .ask (.inr z) fun r => .ret (r, b)) (.init J) Prod.fst
def left := ((((kept loads F ρ Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)).comp <|
    renamed fun | .inl x => .ask (.inl (.inl x)) .ret | .inr z => .ask (.inl (.inr z)) .ret).comp
  (behind (Crossed.judge (Y := Unit) party) (fun _ => none) Prod.fst)).comp <| renamed fun
    | .inl z => .ask (.inl z) .ret | .inr (.inl s) => .ask (.inr s) .ret | .inr (.inr _) => pure ()).comp
  (Solvers.sided (R := fun _ : Crossed.Side J.plan => Unit) (OnKem.half party G))
def compiled := (((left loads F ρ Q party G).comp (behind Links.Joins.relabel (fun _ => False) Prod.fst)).comp (Early.guarding J.wider)).comp
  (Early.compiler _ _ J.engine L)
/-- Down to the ideal key generation, for the guess g of the session. -/
def guessed (g : ℕ) := (((((compiled loads F ρ Q L party G).comp
  (Engine.Shared.simulator (naming L (Program.setup T N C R)) (Program.rules T N C R n))).comp
  (behind (Program.translator (many J.late T N C loads (F.over ρ) Q) T N C R) [] Prod.fst)).comp (guesser T N C loads (F.over ρ) Q g)).comp
  (simulator T N C (F.over ρ))).comp (Whole.Joins.toIdeal T N C loads (F.over ρ))
end Layers
/-- A move of F that is not marked costs k calls at most. The last step costs l calls and the credit φ of the state at most, where the credit
starts at 0, does not grow at a store, and grows by k at most at such a move. So the last step may read a log of the moves again. -/
def Paced {D : Type} (F : Later O RO D α) (ρ : Routing O RO) (k l : ℕ) : Prop := ∃ φ : F.S → ℕ, φ F.init = 0 ∧ (∀ y s, φ (F.store y s) ≤ φ s) ∧
  (∀ x s, ¬ F.isOracle x → Law.Spends (fun _ => true) ((F.answer x s).via ρ.route) k fun r _ => φ r.2 ≤ φ s + k) ∧
  ∀ a s, Law.Calls (fun _ => true) ((F.last a s).via ρ.route) (l + φ s)
/-- The layer K is the code of the reduction f, and it answers a marked call as Passes asks. Under the premise p it makes a named quantum program
of each adversary with M moves, with w (M + 2) + l classical calls of its own and m (M + 2) other calls below. -/
def Codes {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (p : Prop) (K : Layer I R α I' R' α') (f : (I → Prog Q R α) → I' → Prog Q' R' α')
    (o : Q → Bool) (o' : Q' → Bool) (k w l m : ℕ) : Prop :=
  (∀ A, K.run A = f A) ∧ (∀ x s, o x → ∃ y, Leans o' y k ∧ K.host x s = (·, s) <$> y) ∧ (p → ∀ 𝒜 q d h M, Counts 𝒜 o q d h M →
    Runs K o' 𝒜 k q d (w * (M + 2) + l + (k + 1) * h) ∧ Sends o' (K.run 𝒜.shadow) (m * (M + 2)))
variable (loads F ρ Q κ σ) in
abbrev Attacker := _root_.Quantum.Attacker (Unit × Crs (Program.setup T N C R)) _
  (Two (Asking (face J loads (F.over ρ) Q) J.engine) (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)) α
/-- **The game answers a call in superposition by at most one call of a random oracle and keeps its state**, and the chance of a shadow is its chance by
Born's rule. -/
def Played : Prop := Always fun _ N _ _ J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G Φ => Answers F ρ → ∀ k l,
  let K := Layers.game loads F ρ Q L n party G Φ
  Codes (Paced F ρ k l) K (fun (A : Adversary J loads F ρ Q κ σ) _ => derived Φ (real L n party G A)) mark (fun _ => true) 0 (2 ^ 15 + 6 * N + 2 * k) l 0 ∧
  ∀ (𝒜 : Attacker loads F ρ Q κ σ) q d h, 𝒜.Caps mark 1 q d h →
    ByBorn (laws (Oracles.law J ρ) K.ν) ((𝒜.through K).tree ()) 𝒜.start (forgery L n party G Φ 𝒜.shadow)
/-- **The solvers in the terms on keys are named layers**, as in Claim.KeySolvers. For the forms of this folder and 2 ^ 64 moves they make
2 ^ 79.7 classical calls of their own and 2 ^ 78.1 calls of their challengers (computed). No claim takes them to the usual model of queries. -/
def KeySolvers : Prop := Always fun _ N _ _ J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G _ => Answers F ρ → ∀ k l,
  let Y (A : Adversary J loads F ρ Q κ σ) := real L n party G A; let y := Layers.real loads F ρ Q L n party G
  let D (A : Adversary J loads F ρ Q κ σ) := reading L n A; let d := Layers.reading loads F ρ Q L n _
  let e := d.comp (Solvers.network party J.prf J.flat); let p := Paced F ρ k l
  let F₀ := OnKem.half party G; let w := 2 ^ 15 + 6 * N + 2 * k; let m := 2 ^ 14 + 8 * N
  (Codes p (y.comp Solvers.rooted) (fun A _ => rooted (Y A)) mark Sum.isLeft 0 w l m ∧
    Codes p (y.comp Solvers.toRuns) (fun A _ => toRuns (Y A)) mark Sum.isLeft 0 w l m ∧
    Codes p ((y.comp Solvers.reader).comp Solvers.toErrors) (fun A _ => toErrors (Drawer.reader (Y A))) mark Sum.isLeft 0 w l m ∧
    Codes p ((y.comp Solvers.reader).comp Solvers.toHash) (fun A _ => Links.toHash (Drawer.reader (Y A))) mark (fun _ => true) 0 w l 0) ∧
  (∀ a, Codes p (e.comp (Solvers.toCca F₀ a)) (fun A => toCca F₀ (Crossed.network party J.prf J.flat (D A)) a) mark (onBelow Sum.isLeft) 0 w l m) ∧
  Codes p (e.comp (Solvers.toSlots F₀)) (fun A _ => toPrfOfSlots F₀ (Crossed.network party J.prf J.flat (D A))) mark (onBelow Sum.isLeft) 0 w l m ∧
  Codes p (d.comp (Solvers.toSession party F₀ J.prf J.flat)) (fun A _ => Crossed.toSession party F₀ J.prf J.flat (D A)) mark (onBelow Sum.isLeft) 0 w l m ∧
  Codes p (d.comp (Solvers.toStored party F₀ J.flat)) (fun A _ => Crossed.toStored party F₀ J.flat (D A)) mark (onBelow Sum.isLeft) 0 w l m ∧
  Codes p (Layers.finder loads F ρ Q L n party G) (fun (A : Adversary J loads F ρ Q κ σ) _ => finder L n party G A) mark Sum.isLeft 0 w l m
/-- **So are the solvers for the engine's lattice problems**, with 2 ^ 86.7 classical calls of their own in the same setting. -/
def EngineSolvers : Prop := Always fun T N C R J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G _ => Answers F ρ → ∀ k l,
  let ν := naming L (Program.setup T N C R); let r := Program.rules T N C R n; let P := drawn J loads F ρ Q
  let Row {ι : Type} (S : Layer _ _ _ ι Nothing Bool) : Prop := Codes (Paced F ρ k l) ((Layers.compiled loads F ρ Q L party G).comp S)
    (fun A : Adversary J loads F ρ Q κ σ => S.run (compiled L (left party G A))) mark (fun _ => false) 2 (2 ^ 21 + 2 ^ 9 * k) l 0
  (∀ i, Row (forTrapdoor ν r P i)) ∧ ∀ i back, Row (solving ν r P i back (forCk ν)) ∧ (∀ j, Row (solving ν r P i back (forRk ν j))) ∧
    Row (solving ν r P i back (forUk ν)) ∧ Row (solving ν r P i back (forSk ν))
/-- **And so is the reduction to the ideal key generation**, for each guess of the session and each later game. A routine passes one call on or
makes two private calls at most. The named program makes 2 ^ 23 (M + 2) + 6 h classical calls by Programs. The counts of Acting bound gains and no
cost, and they are the counts that enter the bound. -/
def Lowers : Prop := Always fun _ _ _ _ J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G _ => ∀ g, let D := Layers.guessed loads F ρ Q L n party G g
  let f (A : Adversary J loads F ρ Q κ σ) := guessed L n (left party G A) g; let o := Keygen.Joins.Ideal.isOracle (F.over ρ)
  Is D f mark o 5 (2 ^ 23) (2 ^ 10) ∧ D.Profile mark o (max · 2) ∧
    ∀ A q d h M, Acts mark q d h A → Sends mark A M → Acting (f A) q d (h + 137 * M) (M + 1)
/-- **The private answers of this reduction have a one-to-one code in a finite group.** So a solver behind it has such a code if the solver
after the ideal key generation has one. The widest answer is a whole toss of 2 ^ 33.8 bits (computed). -/
def Coded : Prop := Always fun _ _ _ _ J loads _ _ _ F ρ Q L n _ _ _ _ _ _ party G _ => ∀ g,
  KeySeed.Coded (Layers.guessed (J := J) loads F ρ Q L n party G g).V fun _ => true
end Graupel.Keygen.Quantum.Joins
