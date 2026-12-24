import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Steps
noncomputable section
namespace Moulin.Proof.Major.Firm
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def probe (b s : State G) : X Bool := pure (decide (b = s))
theorem maps {γ γ' δ : Type} {p : PMF β} {g : β → γ} {g' : β → γ'} {f : γ → δ} {f' : γ' → δ} (h : ∀ r, f (g r) = f' (g' r)) :
    (p.map g).map f = (p.map g').map f' := by
  rw [PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · p) (funext h)

end Moulin.Proof.Major.Firm
