import Moulin.Hidden
import Moulin.RedDef
import Model.PH.Defs
/-! The reductions for the secrecy of shares. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.Fig Fields Classical
noncomputable section
/-- The bytes, read as 1,280 values modulo P and as values modulo q. -/
def guessOf (o : Guess) : (Party × Nat) × E2E.Vec :=
  ((party o.1, o.2.1), ⟨if h : ∃ l : List FP, l.length = 1280 ∧ encP l = o.2.2.nat then choose h else [],
    if h : ∃ l, encQ l = o.2.2.nat then choose h else []⟩)
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def advH (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans Guess) : RAdv K ((Party × Nat) × E2E.Vec) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map fun r => guessOf r.1
def reduceH (A : Prog (Cmd XQ) Threshold.Ans Guess) (n k r g : Nat) : Red :=
  let U := setupOf W; let cap := Lim.cap ⟨n, k, r, g⟩; let B := advH code room W U A
  let F := forger (wide U cap) cap a1025 false (SR.simS K codec U cap n k r B) (guessedC (wide U cap))
  ⟨distOf F, solveOf F, kemProg codec (rprog U cap n false (Borne U) B rfound)⟩
end
end Threshold.Moulin
