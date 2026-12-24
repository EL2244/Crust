import Graupel.Adaptive.Keys.Statement.Claim
import Graupel.Statement.Costs
/-! # Graupel under adaptive corruption, after influenced keys: the reductions as single layers, and what they ask

Each reduction to a lattice problem or to key-only forgery is one composed layer, which runs the adversary once. Lean
counts calls, and no time or memory. The work outside the counts is that of Adaptive.Whole.Statement.Costs, with these
additions. The layer imitate looks up at most 256 gate values for each message of step W1. The layer toSign computes the
added amount for each of the 20,481 values of an attempt, from two parts for each signer. After the ideal key generation,
the reductions to the hash, to ring-LWE under the opening key and to circular security draw Γ at the moved centre, draw
once from the sampler that the adversary names, and form the halves c0, all at the choice. The solvers of the generator
and of the lock draw Γ at the change. The sampler is a law here and no program. So no claim counts its work, and these
three terms have content only where the sampler is code. All reductions read the centre, a real vector. -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
variable {S : Source} (D : Drift S) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)

namespace Solver
variable (S) in
/-- The chain down to the game with one ideal signer, then with a uniform table, then on fresh blocks. -/
def central := ((front S F T N).comp (imitate S F T N)).comp (toSign S E T)
def tableless := (central S F T N).comp (toCore D)
def freshBlocks := (tableless D F T N).comp (toInner D)
/-- The solvers of the generator and for lock secret m, and the key-only forger. -/
def generator := (tableless D F T N).comp (toBlocks rel D)
def lock (m : Fin 5) := ((freshBlocks D F T N).comp (toLock rel D)).comp (Centre.reduction (Sign.setup caps engine) m)
def forger := ((freshBlocks D F T N).comp (toStatic D)).comp (toForger rel D)
set_option exponentiation.threshold 500 in
/-- The layers give the advantages that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel,
  (∀ S (D : Drift S) (A : Adversary S F T N), let B := After.central F T N A
    advGenerator rel D B = advantage Graupel.generator ((generator D F T N rel).run A ()) ∧
    advLock rel D B = ∑ m, advantage lockLwe ((lock D F T N rel m).run A ()) ∧
    advForgery rel D B = World.rom.nma65 true ((forger D F T N rel).run A)) ∧
  (∀ A : Adversary dealer F T N, Dealt.table rel (After.central F T N A) =
    advantage openingLwe (((central dealer F T N).comp (Dealt.toOpening rel)).run A ()) +
      advantage circular (((central dealer F T N).comp (Dealt.toCircular rel)).run A ())) ∧
  ∀ A : Adversary ideal F T N, Ideal.table rel (After.central F T N A) =
    advantage IdealKeygen.openingLwe (((central ideal F T N).comp (Ideal.toOpening rel)).run A ()) +
      advantage IdealKeygen.circular (((central ideal F T N).comp (Ideal.toCircular rel)).run A ())
end Solver
/-- For an adversary with at most qH oracle calls and M other moves, for both sources and all counts: the four reductions on
the table ask once; the reduction to the generator asks for at most 2 ^ 64 blocks, and that to each lock secret for at most
2 ^ 60 * 768 * 64 rows; and the key-only forger calls the hash at most qH + 2 ^ 29 (M + 1) times. The reduction to the hash
asks nothing of a game. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (rel : Bool),
  (∀ B, Asks ((Dealt.toOpening rel).run B ()) 1 ∧ Asks ((Dealt.toCircular rel).run B ()) 1) ∧
  (∀ B, Asks ((Ideal.toOpening rel).run B ()) 1 ∧ Asks ((Ideal.toCircular rel).run B ()) 1) ∧
  ∀ S (D : Drift S) (A : Adversary S F T N) (qH M : ℕ), 1 ≤ T → T ≤ N → N ≤ 128 → Bounded F T N A qH M → let B := central F T N A
    Asks ((toBlocks rel D).run (tableless D B) ()) (2 ^ 64) ∧
    (∀ m, Asks ((Centre.reduction (Sign.setup caps engine) m).run ((toLock rel D).run (freshBlocks D B)) ()) (2 ^ 60 * 768 * 64)) ∧
    ∀ x, Asks ((toForger rel D).run ((toStatic D).run (freshBlocks D B)) x) (qH + 2 ^ 29 * (M + 1))
end Graupel.Adaptive.After
