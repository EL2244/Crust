import Graupel.Keygen.Quantum.Statement.Tools
import Graupel.Keygen.Program.Statement.Dealerless
import Graupel.Statement.IdealKeygen.Tied
/-! # Graupel with no dealer on ideal channels, against quantum adversaries

Games 4 to 8 of Theorem 2 in proofs/graupel-quantum.md, and their join with the engine on ideal channels. The games are those of
Whole.Statement.Game and Program.Statement.Dealerless, with the limits that these files list. The adversary calls the oracles of
signing and the streams of the three coins of the checks in superposition. All its other moves are classical.

*The checks* have no term in the number of calls. A coin stays uniform until its round is complete, whatever the adversary has read,
and in almost all tables each item that is fixed before meets its fair share of bad coins (Common.Coins). So the first claim holds for
every program. *The signing bound* is that of IdealKeygen.Tied, with its premises and its coarser terms, at the adversary's own q and d.
*The solvers* have the adversary's first vector and hold the streams of the coins as private random functions, and no term pays for that.
The term on the PRF of signing lies inside the price, where proofs/graupel-quantum.md has it outside. Calls are counted, and work is not.
*Not covered here:* real messages, many sessions, resharing and the strong forms. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Finset Common Common.Threshold Whole _root_.Quantum
open Checks (P')
open IdealKeygen (forgeTied Blind Correct)
open Program (Sized single rules draw layout)
open Program.Quantum (Counts ByBorn Suits lifted mark)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-- The MAC check, false items and the tails, with 2 ^ (-230) for each of the three coins. -/
def checks : ℝ := 2 / P' ^ 3 + 2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 ^ (-138.9 : ℝ) + 3 / 2 ^ 230
/-- **Games 4 to 8 hold for every program**, with any number of calls. -/
def ToIdeal : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Whole.Adversary T N C loads F), T ≤ N → N ≤ 128 → #C < T →
  Whole.forge T N C loads F A ≤ checks + price (forgeTied seeds F T N C (fun _ _ _ _ _ => True) (tied T N C loads F A))

/-! ## The bound -/
/-- A bound for adversaries over the ideal engine, by the evaluator's error ε and the count D of quantumBound. -/
abbrev Bound := ∀ T N C loads {E : Evaluator} (F : Primitives E), ℝ → Whole.Adversary T N C loads F → ℝ → ℝ
/-- The count for q calls in superposition in d layers, h classical calls and M messages. -/
def depth (q d h M : ℕ) : ℝ := d * q + calls (q + (h + 3 * M)) (M + 1)
/-- Down to the problems of the signing claim. -/
def plain : Bound := fun T N C loads _ F ε A D => let B := untied T N C loads F A
  checks + price (quantumBound D ε (IdealKeygen.outer F T N C B) (IdealKeygen.machinery F T N C B) (IdealKeygen.core F T N C B))
/-- The same with x in place of the generator's term and y in place of the forger's chance. -/
def replaced (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Bound := fun T N C loads _ F ε A D =>
  let B := untied T N C loads F A
  checks + price (quantumBound D ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.staying F T N C B + x ((IdealKeygen.Solver.generator F T N C).run B ()))
    (2 ^ (1.21 : ℝ) * y ((IdealKeygen.Solver.forger F T N C).run B)))
/-- The bound b holds over the ideal engine. -/
def Holds (b : Bound) : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) (A : Whole.Adversary T N C loads F) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E → Correct E ε → Acts (isOracle T N F) q d h A → Sends (isOracle T N F) A M →
  Whole.forge T N C loads F A ≤ b T N C loads F ε A (depth q d h M)
/-- The marked calls of the later rounds. -/
abbrev marked (x : Whole.Call T N F) : Bool := isOracle T N F (.inl x)
/-- The bound b holds behind the engine on ideal channels, for n runs of single parties and the first session that passes round 22. -/
def Joins (b : Bound) : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) R n
  (𝒜 : Program.Quantum.Adversary (single (host T N C loads F)) T N C R) (q d h M : ℕ), Sized T N C → 0 ≤ ε → Blind E → Correct E ε →
  Counts 𝒜 (mark (marked T N F)) q d h M → let H := single (host T N C loads F); let ρ := rules T N C R n; let P := (draw H T N C R).after layout
  (Program.Quantum.real H T N C R n).chance 𝒜.shadow ≤ P.trapdoorTerms ρ 𝒜.shadow + Moulin.Engine.soundnessError n +
    Moulin.Engine.factor n * (P.hidingTerms ρ 𝒜.shadow + b T N C loads F ε (lifted n 𝒜).shadow (depth q d h M))
/-- **Theorem 2 from Game 3 on**, over the ideal engine and behind the engine on ideal channels. -/
def Unforgeable : Prop := Holds plain ∧ Joins plain
/-- The same with LWE modulo 769 for the generator, and with MLWE and SelfTargetMSIS for key-only forgery. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, Holds (replaced x y) ∧ Joins (replaced x y)

/-! ## The game and the solvers as quantum programs -/
abbrev Adversary := Program.Quantum.Ideal (host T N C loads F)
/-- **The game answers a call in superposition by one call of a random oracle and keeps its state**, so the claims Played, Lifted and
Solvers of Program.Statement.Quantum apply to it. The chance of a shadow is its chance by Born's rule. -/
def Played : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E), let H := host T N C loads F
  Suits H (marked T N F) 8960 ∧ ∀ (𝒜 : Adversary T N C loads F) q d h, 𝒜.Caps (isOracle T N F) 1 q d h →
    ByBorn H.ν (after H.init fun y => (𝒜.tree y.1).serve (H.ideal N C) (fun a s => H.last a s.2) (false, y.2)) 𝒜.start
      (Whole.forge T N C loads F 𝒜.shadow)
/-- Each classical adversary meets the premise with no quantum call. -/
def Covers : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Whole.Adversary T N C loads F) (h M : ℕ),
  Whole.Counted T N C loads F A h M → Acts (isOracle T N F) 0 0 h A ∧ Sends (isOracle T N F) A M
/-- The draw of the seed and the exchange of two points, as a layer. -/
def reseed : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) (Given E) (IdealKeygen.Reply F T N) (Forgery types) where
  σ := (Key × Table) × IdealKeygen.Bodies
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first y := (fun s => (IdealKeygen.Tied.reseen s y, (s, y.1), 0)) <$> sample (seeds y.1.ρ)
  host x u := (fun r => (r.1, u.1, r.2)) <$> (IdealKeygen.exchange F T N u.1.1 u.1.2 x u.2).via fun y => .ask (.inl y) .ret
  last f _ := pure f
/-- The reduction to the game after the ideal key generation. -/
def front := (toIdeal T N C loads F).comp (reseed T N F)
/-- **For a call in superposition the reduction makes at most one private call and then one call below.** By its code it passes the call on,
or answers it from a private stream or a drawn one. -/
def Named : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E),
  (∀ A, (front T N C loads F).run A = untied T N C loads F A) ∧
  Passes (front T N C loads F) (isOracle T N F) (IdealKeygen.isOracle F T N) 1 3 2
variable {T N} in
/-- The solvers behind the layer D are named quantum programs on the registers of 𝒜, in the form of IdealKeygen.Solver.Lifted and
IdealKeygen.StandardSolvers. A routine makes at most two calls, or j calls for the PRF and the hash, and at most one call of the forger's
routine goes to the hash of its problem. Each solver makes at most n classical calls of its own, and the solver against the PRF calls its
challenger at most p times. The last clause covers the solvers of LWE, MLWE and SelfTargetMSIS. -/
def Rows {I Q α : Type} {R : Q → Type} (D : Layer I R α (Given E) (IdealKeygen.Reply F T N) (Forgery types)) (𝒜 : Attacker I Q R α)
    (j q d h n p : ℕ) : Prop :=
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Proof.Solver.Lifts (D.comp L) (fun _ => o) 𝒜 a k q d (n + k * h) m
  let f := D.comp (IdealKeygen.Solver.forger F T N C)
  Row (IdealKeygen.toPrf F T N C) false j p ∧ Row (IdealKeygen.toCollision F T N C) false j 0 ∧
  Row (IdealKeygen.Solver.opening F T N C) false 2 1 ∧ Row (IdealKeygen.Solver.circular F T N C) false 2 1 ∧
  Row (IdealKeygen.Solver.generator F T N C) false 2 (2 ^ 64) ∧
  (∀ i, Row (IdealKeygen.Solver.lock F T N C i) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (IdealKeygen.Solver.forger F T N C) true 2 0 ∧
  (∀ a n m, (Proof.Solver.capped (Proof.Solver.served f 𝒜) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved f (D.comp (IdealKeygen.Solver.generator F T N C)) 𝒜 q d (n + 2 * h)
/-- **Each solver in the bounds is a named quantum program.** The work that Whole.Costs names is not counted. As written, the lock's solvers hold
2 ^ 91.6 values and the forger 2 ^ 84.6, which they read in superposition (Graupel.Statement.Solvers). -/
def Solvers : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (𝒜 : Adversary T N C loads F) (q d h M : ℕ),
  Counts 𝒜 (isOracle T N F) q d h M → Rows C F (front T N C loads F) 𝒜 1 q d h (2 ^ 24 * (M + 3)) (2 ^ 14 * (M + 3))
/-- **The same behind any layer D that passes calls** into the game over the ideal engine, if each routine of D passes one call on or makes
two private calls at most, and if the run of D sends M' messages. The half of each row on the usual model of queries has content only if
the private answers of D have a finite code. -/
def Behind : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (I Q α : Type) (R : Q → Type)
  (D : Layer I R α Unit (Tamper.Named (Whole.Call.Ans T N F) Names) (Forgery types)) o (k w m : ℕ) (𝒜 : Attacker I Q R α) (q d h M M' : ℕ),
  Passes D o (isOracle T N F) k w m → D.Profile o (isOracle T N F) (max · 2) → Counts 𝒜 o q d h M → Sends (isOracle T N F) (D.run 𝒜.shadow) M' →
  Rows C F (D.comp (front T N C loads F)) 𝒜 2 q d h ((4 * w + 2 ^ 25 * (m + 1)) * (M + 2)) (2 ^ 14 * (M' + 3))
/-- The checks cost no more than in the classical claim. -/
def Figure : Prop := checks ≤ 2 ^ (-130.5 : ℝ)
end Graupel.Keygen.Quantum.Ideal
