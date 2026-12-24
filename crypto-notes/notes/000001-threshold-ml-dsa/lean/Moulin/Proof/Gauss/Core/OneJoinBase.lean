import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Core.Join
open Classical Function Common
open scoped ENNReal
variable {I I' Q Q' α β σ τ κ Z : Type} {R' : Q' → Type}

@[simp] theorem lawWith_pure (h : (y : Q') → τ → PMF (R' y × τ)) (a : β) (t : τ) :
    lawWith h (pure a : Prog Q' R' β) t = pure (a, t) := rfl

end Shared.Gauss.Core.Join
