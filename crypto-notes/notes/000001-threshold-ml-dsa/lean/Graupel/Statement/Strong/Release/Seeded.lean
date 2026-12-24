import Graupel.KeySeed.StatementQuantum
import Graupel.Statement.Strong.Release.Clear
import Graupel.Statement.Strong.Release.Costs
import Graupel.Statement.Strong.Release.List
/-! # Graupel: the strong forms at a true release, with a dealer that expands the signing key from a seed

The games of this folder start from the dealer's keys, so the transfer of Graupel/KeySeed applies to them, with the model of
the expansion and the limits that are named there. Two further random oracles apart from H stand for the expansion, and no
claim takes the step to a forger with one function H. Seeded adds the loss to the chance of each goal for classical
adversaries. Four claims write out the bounds, classical and quantum, for the form by points and for the one-more, list and
strong forms. Each holds on ciphertexts and, at 2 ε, in the clear, with each choice of FromStandard for the generator's term
and for key-only forgery. By points and in the clear this is the shape of Theorem 1 in proofs/graupel-strong.md for a seeded key, with either ending. That
theorem has one ε, and the factor 2 ^ 1.21 falls
here on the whole term for the key. The quantum bounds have the root form of StatementQuantum in KeySeed, so an advantage
may lose a factor 2.

The terms are advantages of reductions that run unseeded A. For a classical A this program makes the moves of A (Transfer),
so Costs and Few count the calls of the reductions. For a quantum A it runs the shadow, which is no feasible program.
SeededLifted names a quantum program for each term, beside two more private random oracles. No claim counts gates, time
or memory, and the uncounted work is that of Costs.

Take ε = 2 ^ (-130.91), 2 ^ 64 messages, lists of up to 2 ^ 61 signatures, 128 seeds and all advantages at zero. At 2 ^ 128
calls of the game's oracles and as many of the expansion, the classical bounds are under 2 ^ (-125.4) by points and for the
one-more and list forms, and under 2 ^ (-125.3) for the strong form, where proofs/graupel.md has 2 ^ (-126.8). At
d = q = 2 ^ 64 the four quantum bounds are under 2 ^ (-122.5), where Table 2 of proofs/graupel-quantum.md has 2 ^ (-124.9). With 2 ^ 128
classical calls beside these, the strong bound is under 2 ^ (-119.6) and the others are under 2 ^ (-121.4). The quantum bound
by points is void from about d q = 2 ^ 249 at d = q, and so is the strong one. The strong bounds are void much earlier at small
depth (from q near 2 ^ 188 at d = 1) and for classical calls (from 2 ^ 192.5 in the classical bound, and from 2 ^ 188.5 in the quantum one). These figures hold on ciphertexts and in the
clear (all computed by code/calc/graupel/lean_bounds.py, at the proved rate 3 / 4 of the key test). A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth).

A tampered key is not covered. The controls are in Witness/Strong/Release/SeededSpec. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Graupel.KeySeed (Keyed Searcher Expand unseeded loss raised privately Coded Further)
open Graupel.OneMore (packing packed toMsis advMsis)
open Graupel.Proof.Solver (Lifts oracles)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type} (win : List Mark → Goal (scheme F T N) α)

/-! ## The games -/
/-- The game with the record, from the keys on. -/
def keyed : Keyed Oracle.Ans (Moves F T N) (Given E) α where
  σ := Config (scheme F T N) × List Mark
  ν := Oracle.dist
  up := call
  start κ := (fun y => (y.1, y.2.1, [])) <$> (KeySeed.atRelease F T N C).start κ
  answer := answer F T N (entries F T N)
  win a s := win s.2 a s.1
/-- The same with v and b read in the clear. The state keeps the keys. -/
def keyedClear : Keyed Oracle.Ans (Moves F T N) (Given E) α where
  σ := Keys × Config (scheme F T N) × List Mark
  ν := Oracle.dist
  up := call
  start κ := (fun y => (y.1, κ, y.2.1, [])) <$> (KeySeed.atRelease F T N C).start κ
  answer x s := (fun r => (r.1, s.1, r.2)) <$> answer F T N (clearEntries F T N s.1) x s.2
  win a s := win s.2.2 a s.2.1
/-- A classical adversary that also calls the two oracles of the expansion. -/
abbrev Seeker (α : Type) := Searcher (Moves F T N) (Given E) α
/-- A quantum one. -/
abbrev QuantumSeeker (α : Type) := Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two (Moves F T N) Expand.Ans) α
/-- With direct draws these are the games of this folder. With at most D seeds and qS calls of the two oracles of the
expansion, the chance of each goal grows by the loss at most. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (α : Type) (win : List Mark → Goal (scheme F T N) α),
  (∀ B, (keyed F T N C win).chance B = success F T N win C B ∧ (keyedClear F T N C win).chance B = successClear F T N win C B) ∧
  ∀ (A : Seeker F T N α) qS D, (∀ i, Law.Calls Sum.isRight (A i) qS) →
    (keyed F T N C win).seeded D A ≤ success F T N win C (unseeded A) + loss qS D ∧
    (keyedClear F T N C win).seeded D A ≤ successClear F T N win C (unseeded A) + loss qS D

/-! ## The bounds -/
/-- With direct draws, unseeded A has the bound limit ε on ciphertexts and limit (2 ε) in the clear. With at most D seeds,
A has the images of these bounds under up. -/
def Within (A : Seeker F T N α) (D : ℕ) (ε : ℝ) (up limit : ℝ → ℝ) : Prop :=
  success F T N win C (unseeded A) ≤ limit ε ∧ successClear F T N win C (unseeded A) ≤ limit (2 * ε) ∧
  (keyed F T N C win).seeded D A ≤ up (limit ε) ∧ (keyedClear F T N C win).seeded D A ≤ up (limit (2 * ε))
section
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
/-- The bound by points for B, as in FromStandard: the advantage against MSIS, and a bound f on the other terms, with x for
the generator's term and y for key-only forgery. -/
def byPoints (n : ℕ) (B : ManyAdversary F T N) : ℝ := advMsis F T N C n (sifted F T N n B) +
  replaced F T N C x y f (Solver.sorted F T N n) B (packed F T N n (sifted F T N n B))
/-- The same for the one-more form and the list. -/
def byCount (n : ℕ) (B : ManyAdversary F T N) : ℝ :=
  advMsis F T N C n B + replaced F T N C x y f (packing F T N n) B (packed F T N n B)
/-- The same for the strong form, with c for the term on two inputs of the hash with equal first 48 bytes. -/
def byHash (c : ℝ) (B : StrongAdversary F T N) : ℝ := advMsis F T N C 2 (Marked.both F T N B) + c +
  replaced F T N C x y f (Solver.alone F T N) B (packed F T N 1 (single F T N B))
end
variable {F T N}
/-- On each path A makes at most qH calls of the game's oracles and qS calls of the expansion. -/
def Seeker.Calls (A : Seeker F T N α) (qH qS : ℕ) : Prop :=
  ∀ i, Law.Calls (onBelow Move.isOracle) (A i) qH ∧ Law.Calls Sum.isRight (A i) qS
/-- On each path A sends at most M messages. -/
def Seeker.Sends (A : Seeker F T N α) (M : ℕ) : Prop := ∀ i, Law.Calls (onBelow (!Move.isOracle ·)) (A i) M
/-- On each path A lists at most n signatures. -/
def Seeker.Short (A : Seeker F T N Many) (n : ℕ) : Prop := ∀ i, Leaves (·.2.2.length ≤ n) (A i)
/-- The counts q, d and h cover the oracles of the expansion too, and the shadow sends at most M messages. -/
def QuantumSeeker.Counts (A : QuantumSeeker F T N α) (q d h M : ℕ) : Prop :=
  A.Caps (oracles Move.isOracle) 1 q d h ∧ Seeker.Sends A.shadow M
/-- The terms for the key in the classical claims: those of keyTerms, or EUF-CMA of the stock signer. -/
def classicalKeyTerms : Set (Ladder.KeyOnly .rom → ℝ) :=
  keyTerms ∪ {y | ∃ passes pre S, 814 ≤ passes ∧ passes ≤ 2 ^ 64 ∧ y = advStock passes pre S}
/-- The classical bounds by points. -/
def SeededByPoints : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ classicalKeyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (A : Seeker F T N Many) (qH qS M n D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → A.Calls qH qS → A.Sends M → A.Short n →
  Within F T N C (pointGoal F T N) A D ε (· + loss qS D) fun ε =>
    byPoints F T N C x y (bound (calls (qH + 11 * n) M) ε) n (unseeded A)
/-- The quantum bounds by points. -/
def QuantumSeededByPoints : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (A : QuantumSeeker F T N Many) (q d h M n D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → A.Counts q d h M → Seeker.Short A.shadow n →
  Within F T N C (pointGoal F T N) A.shadow D ε (raised q d h D) fun ε =>
    byPoints F T N C x y (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε) n (unseeded A.shadow)
/-- The classical bounds for the one-more form, the list and the strong form. -/
def SeededForms : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ classicalKeyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : Seeker F T N Many) n, A.Calls qH qS → A.Sends M → A.Short n →
    let limit (ε : ℝ) := byCount F T N C x y (bound (calls (qH + 7 * n) M) ε) n (unseeded A)
    Within F T N C (moreGoal F T N) A D ε (· + loss qS D) limit ∧ Within F T N C (listGoal F T N) A D ε (· + loss qS D) limit) ∧
  ∀ A : Seeker F T N (Forgery types × Sig), A.Calls qH qS → A.Sends M → let n := calls (qH + 7) M
    Within F T N C (strongGoal F T N) A D ε (· + loss qS D) fun ε =>
      byHash F T N C x y (bound n ε) (n ^ 2 / 2 ^ 387) (unseeded A)
/-- The quantum bounds for these three forms. -/
def QuantumSeededForms : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (q d h M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ (A : QuantumSeeker F T N Many) n, A.Counts q d h M → Seeker.Short A.shadow n →
    let limit (ε : ℝ) := byCount F T N C x y (quantumBound (d * q + calls (q + (h + 7 * n)) M) ε) n (unseeded A.shadow)
    Within F T N C (moreGoal F T N) A.shadow D ε (raised q d h D) limit ∧
    Within F T N C (listGoal F T N) A.shadow D ε (raised q d h D) limit) ∧
  ∀ A : QuantumSeeker F T N (Forgery types × Sig), A.Counts q d h M → let n := calls (q + (h + 7)) M
    Within F T N C (strongGoal F T N) A.shadow D ε (raised q d h D) fun ε =>
      byHash F T N C x y (quantumBound (d * q + n) ε) ((d * q + n) * n / 2 ^ 379) (unseeded A.shadow)

/-! ## Quantum programs -/
/-- Put the layer privately above the first layer P and above the reduction S to MSIS, so that the layers run the shadow of
A. Their advantages are the seven terms for A' (Names), the term s on MSIS and the terms that replace two of the seven
(Further). Where replaced keeps one of these two, Solver.Named shows that it is the term for A'. Named quantum programs play
the layers with the counts of Rows, and all their oracles have a code. -/
def Twins (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types))
    (S : Layer (Given E) (Moves F T N) α (Rho × Mat) Standard.Hash (Vec 5 Fq × Vec 6 Fq)) (A : QuantumSeeker F T N α)
    (A' : Adversary F T N) (s : ℝ) (q d h M own : ℕ) : Prop :=
  let P' := (privately (Given E) α (Moves F T N)).comp P
  let S' := (privately (Given E) α (Moves F T N)).comp S
  let Has {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Two (Moves F T N) Expand.Ans) α I R β) (o : Bool) : Prop :=
    Coded (Two R L.V) (oracles fun _ => o)
  (Solver.Names F T N C P' A.shadow A' ∧ s = World.rom.msis65 (S'.run A.shadow) ∧
    Further (Solver.forger F T N C P) (Solver.generator F T N C P) (Solver.forger F T N C P') (Solver.generator F T N C P')
      A.shadow) ∧
  (Solver.Rows F T N C P' A q d h M own ∧ ∀ a, Lifts S' (fun _ => false) A a 1 q d (own + h) 0) ∧
  Has (Solver.keyed F T N C P') false ∧ Has (Solver.collision F T N C P') false ∧ Has (Solver.opening F T N C P') false ∧
  Has (Solver.circular F T N C P') false ∧ Has (Solver.generator F T N C P') false ∧
  (∀ m, Has (Solver.lock F T N C P' m) false) ∧ Has (Solver.forger F T N C P') true ∧ Has S' false
/-- This holds by points, for the one-more form, whose reductions the list shares, and for the strong form, with the counts
of Solver.Lifted. This claim adds the count for MSIS in the one-more and strong forms. Challengers, StandardSolvers and
StrongCorollaries write the problems as games in which such programs have these advantages, apart from the search for a
collision, which calls no game. -/
def SeededLifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (q d h M : ℕ),
  (∀ n (A : QuantumSeeker F T N Many), A.Counts q d h M → let B : ManyAdversary F T N := unseeded A.shadow
    Twins C (Solver.sorted F T N n) (Solver.msis F T N C n) A (packed F T N n (sifted F T N n B))
      (advMsis F T N C n (sifted F T N n B)) q d h M (2 ^ 23 * (M + 2) + 22 * n) ∧
    Twins C (packing F T N n) (toMsis F T N C n) A (packed F T N n B) (advMsis F T N C n B) q d h M (2 ^ 23 * (M + 2) + 14 * n)) ∧
  ∀ A : QuantumSeeker F T N (Forgery types × Sig), A.Counts q d h M → let B : StrongAdversary F T N := unseeded A.shadow
    Twins C (Solver.alone F T N) (Marked.Solver.msis F T N C) A (packed F T N 1 (single F T N B))
      (advMsis F T N C 2 (Marked.both F T N B)) q d h M (2 ^ 23 * (M + 2) + 14)
end Graupel.Release.Marks
