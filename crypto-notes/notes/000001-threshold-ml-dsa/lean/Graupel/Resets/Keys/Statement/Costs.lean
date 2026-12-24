import Graupel.Resets.Keys.Statement.Claim
import Graupel.Statement.StrongCorollaries
/-! # Graupel under copies, after influenced keys: the reductions as single layers, what they ask, and two terms replaced

Each reduction to a lattice problem or to key-only forgery is one composed layer, which runs the adversary once. Lean
counts calls, and no time or memory. The work outside the counts is that of Resets.Statement.Costs and, below the sums,
that of Adaptive.Keys.Statement.Costs. After the ideal key generation the reductions to the PRF and to the hash also draw
Γ at the moved centre, draw once from the sampler that the adversary names, and form the halves c0. The reduction to the
PRF reads the test on errors, whose cost Tamper.Costs describes, and, for the later counts, the test under the opening key, from the keys that it holds.

The replacements are those of Resets.Statement.Corollaries, with their limits. No claim here counts the calls of the
further solvers. -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (toCore toInner toStatic toBlocks toLock Dealt.table Ideal.table Dealt.toOpening Dealt.toCircular
  Ideal.toOpening Ideal.toCircular)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {S : Source} (D : Drift S) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (rel : Bool)

namespace Solver
variable (S) in
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front S F T N C).comp (imitate S F T N C)).comp (toSign S E T)
def tableless := (central S F T N C).comp (toCore D)
def freshBlocks := (tableless D F T N C).comp (toInner D)
/-- The solvers of the generator and for lock secret m, and the key-only forger. -/
def generator := (tableless D F T N C).comp (toBlocks rel D)
def lock (m : Fin 5) := ((freshBlocks D F T N C).comp (toLock rel D)).comp (Adaptive.Centre.reduction (Sign.setup caps engine) m)
def forger := ((freshBlocks D F T N C).comp (toStatic D)).comp (Adaptive.After.toForger rel D)
set_option exponentiation.threshold 500 in
/-- The layers give the advantages that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C rel,
  (∀ S (D : Drift S) (A : Adversary S E), let B := After.central F T N C A
    advGenerator rel D B = advantage Graupel.generator ((generator D F T N C rel).run A ()) ∧
    advLock rel D B = ∑ m, advantage lockLwe ((lock D F T N C rel m).run A ()) ∧
    advForgery rel D B = World.rom.nma65 true ((forger D F T N C rel).run A)) ∧
  (∀ A : Adversary dealer E, Dealt.table rel (After.central F T N C A) =
    advantage openingLwe (((central dealer F T N C).comp (Dealt.toOpening rel)).run A ()) +
      advantage circular (((central dealer F T N C).comp (Dealt.toCircular rel)).run A ())) ∧
  ∀ A : Adversary ideal E, Ideal.table rel (After.central F T N C A) =
    advantage IdealKeygen.openingLwe (((central ideal F T N C).comp (Ideal.toOpening rel)).run A ()) +
      advantage IdealKeygen.circular (((central ideal F T N C).comp (Ideal.toCircular rel)).run A ())
end Solver
/-- For an adversary with at most qH oracle calls and M other moves, for both sources and all counts: the reduction to the
PRF asks for at most 2 ^ 14 (M + 2) values; the four reductions on the table ask once; the reduction to the generator asks
for at most 2 ^ 64 blocks, and that to each lock secret for at most 2 ^ 60 * 768 * 64 rows; and the key-only forger calls
the hash at most qH + 2 ^ 22 (M + 1) times. The reduction to the hash asks nothing of a game. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (rel : Bool),
  (∀ B, Asks ((Dealt.toOpening rel).run B ()) 1 ∧ Asks ((Dealt.toCircular rel).run B ()) 1) ∧
  (∀ B, Asks ((Ideal.toOpening rel).run B ()) 1 ∧ Asks ((Ideal.toCircular rel).run B ()) 1) ∧
  ∀ S (D : Drift S) (A : Adversary S E) (qH M : ℕ), Bounded A qH M → let B := central F T N C A
    Asks ((toPrf S F T N C (rule F C rel)).run A ()) (2 ^ 14 * (M + 2)) ∧
    Asks ((toBlocks rel D).run (Adaptive.After.tableless D B) ()) (2 ^ 64) ∧
    (∀ m, Asks ((Adaptive.Centre.reduction (Sign.setup caps engine) m).run ((toLock rel D).run (Adaptive.After.freshBlocks D B)) ())
      (2 ^ 60 * 768 * 64)) ∧
    ∀ x, Asks ((Adaptive.After.toForger rel D).run ((toStatic D).run (Adaptive.After.freshBlocks D B)) x) (qH + 2 ^ 22 * (M + 1))
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) ε qH M,
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded A qH M →
  let limit (rel : Bool) (ε : ℝ) := bound (calls qH M) ε (advPrf F T N C A rel + advCollision F T N C A)
    (table rel (central F T N C A) + x ((Solver.generator D F T N C rel).run A ()) + advLock rel D (central F T N C A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F T N C rel).run A))
  forge S F T N C (opened F C) A ≤ limit false ε ∧ forge S F T N C (answered F C) A ≤ limit true ε ∧
    forge S F T N C (passed F C Answered) A ≤ limit true ε ∧ forge S F T N C (passed F C Opens) A ≤ limit true ε ∧
    forge S F T N C (passed F C Clear) A ≤ limit true (2 * ε)
/-- After both sources. -/
def BothWith : Prop := BoundsWith x y Adaptive.After.dealt Dealt.table Tamper.Correct ∧
  BoundsWith x y Adaptive.After.drawn Ideal.table IdealKeygen.Correct
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, BothWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → BothWith x (advStock passes pre S)
end Graupel.Resets.After
