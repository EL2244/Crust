import Sylvanite.Spec.Math.Quantum.PrfIter
import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
/-! Experiments on one of several keys, as one experiment that follows the making of its key. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Y β : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {u : ℕ}

abbrev Exp (R : Q → Type) (M : Reg Q) (Y : Type) (RY : Y → Type) :=
  Prog R M (Q ⊕ Y) (SumR R RY) Bool

/-- Chooses the place of the given key, makes the others and runs the experiment. -/
noncomputable def among (mk : Comp Q R β) (F : List β → Fin (u + 1) → Exp R M Y RY) (k : β) :
    Exp R M Y RY := do
  let n ← coin (PMF.uniformOfFintype (Fin (u + 1)))
  let ks ← liftR (liftL (iter mk u))
  F (ks.insertIdx n k) n

end Sylvanite.Quantum
