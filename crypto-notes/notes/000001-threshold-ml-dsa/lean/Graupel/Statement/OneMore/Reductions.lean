import Graupel.Statement.LastMessage.Rows
import Graupel.Statement.OneMore.Single
import Graupel.Statement.OneMore.Tally
open Graupel.LastMessage Graupel.Reductions
/-! # Graupel: the reductions for one-more unforgeability -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

section
variable (A : Adversary F T N)
/-- The adversary against the game on single attempts. -/
def counted := (counting (rosters E T N C) caps).run ((toWide F T N C).run A)
/-- The same against the game in which one ideal party answers for all honest parties. -/
def handed := Up.Held.caller (rosters E T N C) caps 0 ((toHanded (rosters E T N C) (links F T N C) caps _).run
  ((Reductions.control (rosters E T N C) (links F T N C) caps _).run (counted F T N C A)))
/-- The same, once it has chosen one signature. -/
def central := (sift caps engine.toEngine).run (handed F T N C A)
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F T N C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := (drop caps).run (toInner.run (tableless F T N C A))
/-- The advantage against the PRF. -/
def advPrf : ℝ := advantage (prf F) ((toPrf F T N C).run A ())
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (LastMessage.toOpening.run (central F T N C A) ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular (LastMessage.toCircular.run (central F T N C A) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ())
/-- The sum of five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ())
/-- The sum of the terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger
sees all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger caps engine).run (freshBlocks F T N C A))
end
variable (n : ℕ) (A : ManyAdversary F T N)
/-- The adversary with its signatures packed. -/
def packed : Adversary F T N := (packing F T N n).run A
/-- ML-DSA-65's own instance of MSIS. -/
def advMsis : ℝ := World.rom.msis65 ((toMsis F T N C n).run A)
end Graupel.OneMore
