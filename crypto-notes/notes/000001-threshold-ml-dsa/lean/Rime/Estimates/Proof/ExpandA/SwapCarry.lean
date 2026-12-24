import Rime.Estimates.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Estimates.Wide.Swap
open Classical Function Common
section
variable {I Q Q' α Z β σ : Type} {V : Z → Type}
def whole' : (z : Spot ⊕ Z) → Kept V z → With V z | .inl _, u => u.1 | .inr _, v => v
end
end Rime.Estimates.Wide.Swap
