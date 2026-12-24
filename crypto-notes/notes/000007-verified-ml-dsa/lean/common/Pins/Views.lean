import Pins.Probes
import Runs.Play
import Signer.Game
/-! What the game shows of a small program on two secrets. -/
namespace MlDsa.Probe
open Processor
variable (i : Bool) (p : Probe)
/-- Both calls are set up as the theorems ask, and what the game shows of them is in the relation R. -/
def Views (X : Callee Probe Unit) (R : List Ev → List Ev → Prop) : Prop :=
  (∀ b, ((p.shell i).call (p.binary i) proc () (ins b)).Ready ((p.shell i).start () (ins b)) (ins b)) ∧
  ∃ u v, Gives oracle (X (p, p.shell i) () (ins false)) u ∧ Gives oracle (X (p, p.shell i) () (ins true)) v ∧ R (u.map outside) (v.map outside)
end MlDsa.Probe
