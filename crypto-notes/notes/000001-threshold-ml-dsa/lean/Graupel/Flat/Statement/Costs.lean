import Graupel.Flat.Statement.Claim
import Graupel.Statement.Costs
/-! # Flat Graupel: what the reductions ask of their problems

Lean counts calls, and no time or memory. Each reduction runs the adversary once and plays the honest parties, so it runs
the evaluator on their blocks, and the evaluator, the hash and the PRF may be any functions. The uncounted work is of the
kinds that Graupel.Statement.Costs lists, with eight products and halves at each last step in place of five. The solver
for the last lock secret also draws and keeps 2 ^ 18 residues, with twelve samples, for each last stream that is read. The finder of collisions calls no problem and has no count.
The solvers of FromLattices make at most four calls of the hash more than the forger (Ladder.KeyOnlyForgery). -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Graupel.Flat.Signer

/-- For an adversary with at most qH oracle calls and M messages. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  Bounded F T N A qH M →
  Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks ((Signer.toOpening caps F.name).run (central F T N C A) ()) 1 ∧
  Asks ((Signer.toCircular caps F.name).run (central F T N C A) ()) 1 ∧
  Asks ((toBlocks caps).run (tableless F T N C A) ()) (2 ^ 64) ∧
  Asks ((toLast caps).run (freshBlocks F T N C A) ()) (12 * (qH + 2 ^ 12 * (M + 2))) ∧
  (∀ m : Fin 4, Asks ((Lock.reduction (setting caps) m.castSucc).run ((toLock caps).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  Asks ((toUnlock caps).run (freshBlocks F T N C A) ()) 1 ∧
  ∀ x, Asks ((Signer.toForger caps).run (freshBlocks F T N C A) x) (qH + 2 ^ 13 * (M + 2))
end Graupel.Flat
