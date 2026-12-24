import Common.Dist
import Common.Laws
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
open Common
noncomputable section
namespace MoulinMajority.Check.Stop
open Classical Finset
open scoped ENNReal
variable {α β σ Q : Type} {R : Q → Type}

def reach (h : (x : Q) → σ → PMF (R x × σ)) (B : σ → Prop) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, s => if B s then 1 else 0
  | .draw p k, s => mean p fun b => reach h B (k b) s
  | .ask x k, s => if B s then 1 else mean (h x s) fun r => reach h B (k r.1) r.2

end MoulinMajority.Check.Stop
