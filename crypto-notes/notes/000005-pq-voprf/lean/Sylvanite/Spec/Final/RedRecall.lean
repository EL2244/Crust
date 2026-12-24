import Sylvanite.Spec.Final.Simulator
/-! Bounds on the hash queries and random-function calls of a simulator, and the prices of the calls it answers. -/
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}

/-- For a hash query the simulator makes at most `a` hash queries and one call of the random
function; for a call `q` at most `w q` hash queries and no such call. -/
structure Simulator.Bounded (Y : Simulator M M Leak) (a : ℕ) (w : SimQ → ℕ) : Prop where
  hashes : ∀ q s, Model.Hashes (Y.step q s) (Sum.elim (Sum.elim M.cost fun _ => a) w q)
  calls : ∀ q s, Calls (Y.step q s) (fun _ => 1) (Sum.elim (Sum.elim 0 fun _ => 1) 0 q)

/-- Costs of KeyGen, a load, Blind, BlindEvaluate, Finalize and a direct evaluation. -/
def SimQ.price (cKey cLoad cBlind cEval cFin cVal : ℕ) : SimQ → ℕ
  | .key _ | .upkeep _ => cKey
  | .corrupt _ | .respond .. => 0
  | .accept .. => cEval
  | .permit .. | .verdict .. => cVal
  | .session .. | .start .. => cLoad + cBlind + cEval + cFin
  | .finish .. => cFin

end Sylvanite.Final
