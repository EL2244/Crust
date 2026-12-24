import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.HashBytes.Base
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {G : Setting} {α : Type}

def Proper {Q : Type} {R : Q → Type} (good : Q → Prop) (rare : (x : Q) → R x → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw p k, P => ∀ b ∈ p.support, Proper good rare (k b) P
  | .ask x k, P => good x ∧ ∀ r, rare x r ∨ Proper good rare (k r) P
structure Sizes (w : Wire G) : Prop where (fits : w.Fits) (ct : ∀ x, (w.ct x).length = 1568) (few : G.n ≤ 10) (pre : w.pre.length ≤ 16)

end Rime.Estimates.Whole
