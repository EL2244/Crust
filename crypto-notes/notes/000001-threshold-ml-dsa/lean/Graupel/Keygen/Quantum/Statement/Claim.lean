import Graupel.Keygen.Quantum.Statement.Solvers
import Graupel.KeySeed.StatementQuantum
/-! # Graupel with no dealer, against quantum adversaries

Theorem 2 of proofs/graupel-quantum.md for one committee, in a coarser form. The game is that of Links.Statement.Own, with all limits that
this file and the files under it list. The adversary calls all random oracles in superposition: those of signing, the streams of the
coins, G for the commitments of rounds 30 and 31, and the engine's G. Its messages to honest parties and its calls of the exchange of keys
are classical.

*The form.* As in proofs/graupel-quantum.md, the terms on keys stand outside, and the price of the engine's commitments is one root around the rest. This
root also pays a write at each toss, for 4 M steps, where that file counts bad coins and has no term in the calls. The
engine's terms count all n runs, where that file guesses one. The price of the commitments of rounds 30 and 31 is a second root inside the
sum over the Q sessions. The engine's coins are fresh in this model, so the search for their keys has no term. One count M bounds all
classical moves that are no calls of oracles, and M ≤ R. The advantages on keys and lattices name neither q nor d, which act through
their solvers. The count is by answered attempts, and the claims have content for L.first = 0 and enough slots, as in Own.
*Size* (computed, with all advantages at 0, ε = 2 ^ (-130.9), 2 ^ 90 classical calls, 2 ^ 64 moves and no fault of the KEM). At
log₂ (q, d) = (64, 40), (64, 64), (96, 64), (128, 40) and (128, 64), one session of 128 honest parties, each with one run, gives -123.6,
-122.5, -91.5, -83.5 and -59.6 in binary logarithms, where Table 2 of proofs/graupel-quantum.md has -128.8, -125.4, -93.6, -85.6 and -61.7. With one honest
party the first two are -128.8 and -123.4, and 2 ^ 10 sessions cost 10 bits. At 2 ^ 128 classical calls and one honest party the bound is
2 ^ (-118.2). It says nothing from d q = 2 ^ 249.1, from q = 2 ^ 209 or from 2 ^ 167.6 classical calls, so Covers does not give back the
classical claim. A search among challenges (an estimate) voids a bound on forgery once sessions times depth times quantum calls near 2^225 (2^113 calls at full depth for one session).
*Assumptions.* The KEM, the PRF, the hash and the lattice problems are assumed hard for quantum solvers that have the adversary's first
vector and private random functions. The solvers call the challengers of the KEM, the PRF and the samples classically. The key-only
forger and the solvers of MLWE and SelfTargetMSIS call the hash of their game in superposition. SelfTargetMSIS is the form with the two
calls of FIPS 204, and the step to its published form is not taken. LWE modulo 769 has 2 ^ 75 samples and is no usual instance. The
hash and the PRF are fixed functions. In the code G names the PRF on the secrets of the KEM, and Q counts sessions.
*Not covered here:* resharing and the strong forms (Joins has them), the ending on a stock signer and the figures of proofs/graupel-quantum.md. Committees
has the sum over many committees. Calls are counted, and work is not. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Finset Function Common Common.Threshold Common.Channels Whole Links _root_.Quantum
open Moulin.Engine (Crs soundnessError)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Engine.Shared (simulator forTrapdoor solving forCk forRk forUk forSk trapdoorTerms hidingTerms)
open Program (rest rules draw Sized everyChance)
open Program.Quantum (Counts ByBorn under)
open _root_.Graupel.Keygen.Quantum.Ideal (Bound)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}

/-! ## The reductions and the bound -/
/-- The calls in superposition. -/
abbrev mark : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool := onBelow (Early.mark fun x => Late.shared (.inl x))
/-- The adversary in the engine's network, for a program B that has the layer of Joined inside. -/
def compiled (B : Cutting J loads F Q) := (Early.compiler _ _ J.engine L).run
  (Cut.guarded J.wider fun y => Prod.fst <$> (B y).serve relabel fun _ => False)
/-- The adversary over the ideal engine. -/
def lowered (B : Cutting J loads F Q) : (many J.late T N C loads F Q).Adversary := Program.translate _ T N C R
  ((simulator (F := J.face loads F Q) (naming L (Program.setup T N C R)) (rules T N C R n)).run (compiled L B))
/-- The engine's terms around the chance x over the ideal engine, under the root for the engine's commitments and tosses. -/
def total (B : Cutting J loads F Q) (q d h M : ℕ) (x : ℝ) : ℝ :=
  let ν := naming L (Program.setup T N C R); let ρ := rules T N C R n; let P := (draw (many J.late T N C loads F Q) T N C R).after Program.layout
  (√(trapdoorTerms ν ρ P (compiled L B) + soundnessError n + Moulin.Engine.factor n * (hidingTerms ν ρ P (compiled L B) + x) +
    Tosses.Lifted.extra J.engine.plan q d h (4 * M)) + Tosses.Lifted.root J.engine.plan q d h (4 * M)) ^ 2
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
/-- The program that is left once the keys are ideal. -/
def left (A : Game.Adversary J loads F Q κ σ) : Cutting J loads F Q := OnKem.alone party G (Own.passed A)
variable (J loads F Q κ σ) in
abbrev Adversary := Attacker (Unit × Crs (Program.setup T N C R)) _
  (Two (Asking (J.face loads F Q) J.engine) (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)) (Forgery types)
abbrev Always (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : ℕ) (_ : Limits) (_ : ℕ) (K₀ : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin N)
    (_ : K₀ → Written.Input (OnKem.format J) κ → Key) (_ : Rooted J.late), Prop) : Prop :=
  ∀ T N C R J loads E F Q L n K₀ κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G Φ, p T N C R J loads E F Q L n K₀ κ σ party G Φ
/-- **From real messages to many sessions over the ideal engine**, for q calls in superposition in d layers, h classical calls of oracles and
M ≤ R other moves. The shadow of a quantum adversary with these counts meets both premises on A. -/
def ToEngine : Prop := Always fun T N C R J loads _ F Q L n _ κ σ _ _ _ party G Φ => ∀ (A : Game.Adversary J loads F Q κ σ) q d h M,
  Sized T N C → Injective party → Acts mark q d h A → Sends mark A M → M ≤ R → let B := left party G A
  Game.forgery L n party G Φ A ≤ Game.keyTerms L n party G Φ A M + 1024 * M / 2 ^ 256 +
    total L n B q d h M (everyChance (many J.late T N C loads F Q) N C (lowered L n B))
/-- The claim for a bound b over ideal channels. -/
def Holds (b : Bound) : Prop := Always fun T N C R J loads E F Q L n _ κ σ _ _ _ party G Φ => ∀ (A : Game.Adversary J loads F Q κ σ) q d h M (ε : ℝ),
  Sized T N C → Injective party → Acts mark q d h A → Sends mark A M → M ≤ R → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  let B := left party G A
  Game.forgery L n party G Φ A ≤ Game.keyTerms L n party G Φ A M + 1024 * M / 2 ^ 256 +
    total L n B q d h M (Late.summed b ε (lowered L n B) q d h M)
/-- **Theorem 2 for one committee, in a coarser form**, down to the problems of the signing claim. -/
def Secure : Prop := Holds Ideal.plain
/-- The same with LWE modulo 769 for the generator, and with MLWE and SelfTargetMSIS for key-only forgery. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, Holds (Ideal.replaced x y)

/-! ## The game and the solvers as quantum programs -/
/-- The whole game, as a map from adversaries to programs on the random oracles. -/
def playing (A : Game.Adversary J loads F Q κ σ) (_ : Unit) := derived Φ (Game.real L n party G A)
/-- **The game answers a call in superposition by one call of a random oracle and keeps its state, so the chance of a shadow is its
chance by Born's rule.** -/
def Played : Prop := Always fun _ N _ _ J loads _ F Q L n _ κ σ _ _ _ party G Φ => let K := Solvers.game loads F Q L n party G Φ
  Is K (playing L n party G Φ) mark (fun _ => true) 0 (2 ^ 15 + 4 * Q + 6 * N) 0 ∧ ∀ (𝒜 : Adversary J loads F Q κ σ) q d h, 𝒜.Caps mark 1 q d h →
    ByBorn (laws (Game.Oracles.law J) K.ν) ((𝒜.through K).tree ()) 𝒜.start (Game.forgery L n party G Φ 𝒜.shadow)
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := Always fun _ _ _ _ J loads _ F Q _ _ _ κ σ _ _ _ _ _ _ => ∀ (A : Game.Adversary J loads F Q κ σ) h M,
  (∀ y, Law.Calls mark (A y) h) → Sends mark A M → ∃ 𝒜 : Adversary J loads F Q κ σ, 𝒜.shadow = A ∧ Counts 𝒜 mark 0 0 h M
/-- **The solvers in the terms on keys are named layers that pass calls**, so Lifts makes quantum programs of them. Each plays the game, passes
a call in superposition to the oracle by one call, and calls its challenger classically. A call for one part of a toss reads the whole
value, of up to 2 ^ 33.8 bits (computed). The count m covers coins, streams and decapsulations together, 2 ^ 78 for 2 ^ 64 moves, and w
grows with the cap Q on sessions. Each solver draws all keys and capsules of the slots at its first step. KeysCoded gives the code that the
step to the usual model of queries needs. -/
def KeySolvers : Prop := Always fun _ N _ _ J loads _ F Q L n _ κ σ _ _ _ party G _ =>
  let Y (A : Game.Adversary J loads F Q κ σ) := Game.real L n party G A; let y := Solvers.real loads F Q L n party G
  let D (A : Game.Adversary J loads F Q κ σ) := Game.reading L n A; let d := Solvers.reading J loads F Q L n _
  let e := d.comp (Solvers.network party J.prf J.flat)
  let F₀ := OnKem.half party G; let w := 2 ^ 15 + 4 * Q + 6 * N; let m := 2 ^ 14 + 8 * N
  (Is (y.comp Solvers.rooted) (fun A _ => rooted (Y A)) mark Sum.isLeft 0 w m ∧ Is (y.comp Solvers.toRuns) (fun A _ => toRuns (Y A)) mark Sum.isLeft 0 w m ∧
    Is ((y.comp Solvers.reader).comp Solvers.toErrors) (fun A _ => toErrors (Drawer.reader (Y A))) mark Sum.isLeft 0 w m ∧
    Is ((y.comp Solvers.reader).comp Solvers.toHash) (fun A _ => Links.toHash (Drawer.reader (Y A))) mark (fun _ => true) 0 w 0) ∧
  (∀ a, Is (e.comp (Solvers.toCca F₀ a)) (fun A => toCca F₀ (Crossed.network party J.prf J.flat (D A)) a) mark (onBelow Sum.isLeft) 0 w m) ∧
  Is (e.comp (Solvers.toSlots F₀)) (fun A _ => toPrfOfSlots F₀ (Crossed.network party J.prf J.flat (D A))) mark (onBelow Sum.isLeft) 0 w m ∧
  Is (d.comp (Solvers.toSession party F₀ J.prf J.flat)) (fun A _ => Crossed.toSession party F₀ J.prf J.flat (D A)) mark (onBelow Sum.isLeft) 0 w m ∧
  Is (d.comp (Solvers.toStored party F₀ J.flat)) (fun A _ => Crossed.toStored party F₀ J.flat (D A)) mark (onBelow Sum.isLeft) 0 w m ∧
  Is (Solvers.finder loads F Q L n party G) (fun (A : Game.Adversary J loads F Q κ σ) _ => Game.finder L n party G A) mark Sum.isLeft 0 w m
/-- **So are the solvers for the engine's lattice problems.** Each answers a call in superposition by two private calls at most, and one such
call may read a whole toss. The count grows with the cap Q on sessions, to 2 ^ 85.6 calls at Q = 2 ^ 10 and 2 ^ 96 at Q = 2 ^ 22 for 2 ^ 64
moves (computed). The first step draws a matrix and a trapdoor for each of 256 (L.tries + 1) names. -/
def EngineSolvers : Prop := Always fun T N C R J loads _ F Q L n _ κ σ _ _ _ party G _ =>
  let ν := naming L (Program.setup T N C R); let ρ := rules T N C R n; let P := (draw (many J.late T N C loads F Q) T N C R).after Program.layout
  let Row {ι : Type} (S : Layer _ _ _ ι Nothing Bool) : Prop := Is ((Solvers.compiled loads F Q L party G).comp S)
    (fun A : Game.Adversary J loads F Q κ σ => S.run (compiled L (left party G A))) mark (fun _ => false) 2 (2 ^ 21 + 2 ^ 10 * Q) 0
  (∀ r, Row (forTrapdoor ν ρ P r)) ∧ ∀ i back, Row (solving ν ρ P i back (forCk ν)) ∧ (∀ j, Row (solving ν ρ P i back (forRk ν j))) ∧
    Row (solving ν ρ P i back (forUk ν)) ∧ Row (solving ν ρ P i back (forSk ν))
/-- **And so is the reduction to ideal channels**, for each guess of the session. A routine passes one call on or makes two private calls at most. -/
def Lowers : Prop := Always fun T N C _ J loads _ F Q L n _ κ σ _ _ _ party G _ => ∀ g, let D := Solvers.lowered loads F Q L n party G g
  Is D (fun A : Game.Adversary J loads F Q κ σ => Late.simulate T N C F (atRun g (lowered L n (left party G A))))
    mark (Whole.isOracle T N F) 4 (2 ^ 22) (2 ^ 8) ∧ D.Profile mark (Whole.isOracle T N F) (max · 2)
/-- **The solvers of the signing bound are named quantum programs behind this reduction.** At 2 ^ 64 moves each makes about 2 ^ 97 classical
calls of its own, and the solver against the PRF calls its challenger 2 ^ 78 times. At this count the step of proofs/quantum-lift.md to the published form
of SelfTargetMSIS would add 2 ^ (-59) to the advantage of each solver, one for each session. Ideal.Solvers names the tables that they hold. -/
def SigningSolvers : Prop := Always fun T N C _ J loads _ F Q L n _ κ σ _ _ _ party G _ => ∀ g (𝒜 : Adversary J loads F Q κ σ) q d h M,
  let D := (Solvers.lowered loads F Q L n party G g).comp (Ideal.front T N C loads F)
  Counts 𝒜 mark q d h M → D.run 𝒜.shadow = untied T N C loads F (Late.simulate T N C F (atRun g (lowered L n (left party G 𝒜.shadow)))) ∧
    Ideal.Rows C F D 𝒜 2 q d h ((2 ^ 24 + 2 ^ 25 * (2 ^ 8 + 1)) * (M + 2)) (2 ^ 14 * (M + 3))
/-- **The answers of all oracles of these solvers have a one-to-one code in a finite group**, so the half of each row on the usual model of
queries has content. The widest answer is a whole toss of 2 ^ 33.8 bits (computed), and each call in that model has this width. -/
def Coded : Prop := Always fun T N C _ J loads E F Q L n _ _ _ _ _ _ party G _ => ∀ g,
  let D := (Solvers.lowered (J := J) loads F Q L n party G g).comp (Ideal.front T N C loads F)
  let Row {ι I X Y α β : Type} {R : X → Type} {R' : Y → Type} (S : Layer ι R α I R' β) (o : Bool) : Prop :=
    KeySeed.Coded (Two R' S.V) (Proof.Solver.oracles fun _ => o)
  let f := D.comp (IdealKeygen.Solver.forger F T N C); let g := D.comp (IdealKeygen.Solver.generator F T N C)
  Row (D.comp (IdealKeygen.toPrf F T N C)) false ∧ Row (D.comp (IdealKeygen.toCollision F T N C)) false ∧
  Row (D.comp (IdealKeygen.Solver.opening F T N C)) false ∧ Row (D.comp (IdealKeygen.Solver.circular F T N C)) false ∧ Row g false ∧
  (∀ i, Row (D.comp (IdealKeygen.Solver.lock F T N C i)) false) ∧ Row f true ∧ Row (f.comp Standard.toMlwe) true ∧
  Row (f.comp Standard.toStmsis) true ∧ ∀ r, Row (g.comp (Standard.toLwe r)) false
/-- **So have those of the solvers on keys and on the engine's lattices**, so Usual applies to them, with 2 q calls on keys and 6 q on lattices.
The width is again 2 ^ 33.8 bits (computed), and no claim bounds it. No claim ties the terms on keys to those of the classical game. -/
def KeysCoded : Prop := Always fun T N C R J loads _ F Q L n _ _ _ _ _ _ party G _ =>
  let Row {ι I X Y α β : Type} {R : X → Type} {R' : Y → Type} (S : Layer ι R α I R' β) (o : Y → Bool) : Prop :=
    KeySeed.Coded (Two R' S.V) (Sum.elim o fun _ => true)
  let y := Solvers.real (J := J) loads F Q L n party G; let d := Solvers.reading J loads F Q L n _; let F₀ := OnKem.half party G
  let e := d.comp (Solvers.network party J.prf J.flat); let c := Solvers.compiled (J := J) loads F Q L party G
  let ν := naming L (Program.setup T N C R); let ρ := rules T N C R n; let P := (draw (many J.late T N C loads F Q) T N C R).after Program.layout
  (Row (y.comp Solvers.rooted) Sum.isLeft ∧ Row (y.comp Solvers.toRuns) Sum.isLeft ∧ Row ((y.comp Solvers.reader).comp Solvers.toErrors) Sum.isLeft ∧
    Row ((y.comp Solvers.reader).comp Solvers.toHash) (fun _ => true) ∧ (∀ a, Row (e.comp (Solvers.toCca F₀ a)) (onBelow Sum.isLeft)) ∧
    Row (e.comp (Solvers.toSlots F₀)) (onBelow Sum.isLeft) ∧ Row (d.comp (Solvers.toSession party F₀ J.prf J.flat)) (onBelow Sum.isLeft) ∧
    Row (d.comp (Solvers.toStored party F₀ J.flat)) (onBelow Sum.isLeft) ∧ Row (Solvers.finder (J := J) loads F Q L n party G) Sum.isLeft) ∧
  (∀ r, Row (c.comp (forTrapdoor ν ρ P r)) fun _ => false) ∧
    ∀ (ι : Type) (pre : ι → _) i back, Row (c.comp (solving ν ρ P i back pre)) fun _ => false
/-- At 2 ^ 128 calls in 2 ^ 64 layers, M ≤ 2 ^ 64 moves and h + 8,960 M ≤ 2 ^ 90, each of the two roots costs the chance x under it a factor
1 + 2 ^ (-20) and a term 2 ^ (-160). Guessed tags and two equal strings of runs cost 2 ^ (-181). Tosses states the range of the roots. -/
def Figure : Prop := ∀ (G : Moulin.Engine.Setup) (Γ : EngineWire.Suite G) (q d h M : ℕ) (x : ℝ), let k := h + 8960 * M
  q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → k ≤ 2 ^ 90 → M ≤ 2 ^ 64 → 0 ≤ x →
  (√(x + Tosses.Lifted.extra Γ.plan q d h (4 * M)) + Tosses.Lifted.root Γ.plan q d h (4 * M)) ^ 2 ≤ (1 + 1 / 2 ^ 20) * x + 1 / 2 ^ 160 ∧
  (√(x + Late.extra q d k M) + Late.root q d k M) ^ 2 ≤ (1 + 1 / 2 ^ 20) * x + 1 / 2 ^ 160 ∧
  (1024 * M / 2 ^ 256 + M ^ 2 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 181
end Graupel.Keygen.Quantum.Claim
