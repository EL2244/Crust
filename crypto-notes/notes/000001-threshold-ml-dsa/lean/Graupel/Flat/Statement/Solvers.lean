import Common.Hops.Statement.Layers
import Graupel.Flat.Statement.Claim
/-! # Flat Graupel: each solver as one layer around the adversary -/
noncomputable section
namespace Graupel.Flat.Solver
open Classical Finset Common
open Graupel.Flat.Signer
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
set_option exponentiation.threshold 400

/-- The layers from the adversary down to one ideal signer. -/
def central := ((toSteps F T N C).comp (toSums F C)).comp (Sums.toSigner E caps T C F.name)
def tableless := (central F T N C).comp (toCore F.name)
def freshBlocks := (tableless F T N C).comp toInner
def opening := (central F T N C).comp (Signer.toOpening caps F.name)
def circular := (central F T N C).comp (Signer.toCircular caps F.name)
def generator := (tableless F T N C).comp (toBlocks caps)
def last := (freshBlocks F T N C).comp (toLast caps)
def lock (m : Fin 4) := ((freshBlocks F T N C).comp (toLock caps)).comp (Lock.reduction (setting caps) m.castSucc)
def unlock := (freshBlocks F T N C).comp (toUnlock caps)
def forger := (freshBlocks F T N C).comp (Signer.toForger caps)
/-- The layers give the advantages that the bound names. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  advOpening F T N C A = advantage openingLwe ((opening F T N C).run A ()) ∧
  advCircular F T N C A = advantage Graupel.circular ((circular F T N C).run A ()) ∧
  advGenerator F T N C A = advantage Flat.generator ((generator F T N C).run A ()) ∧
  advLast F T N C A = advantage lastLwe ((last F T N C).run A ()) ∧
  advLock F T N C A = ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  advUnlock F T N C A = advantage unlockLwe ((unlock F T N C).run A ()) ∧
  advForgery F T N C A = World.rom.nma65 true ((forger F T N C).run A)
end Graupel.Flat.Solver
