import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Games
/-!
Programming the entries of a table into the oracle, and a proof system's simulator as a program that reads and
programs the oracle.
-/
open ENNReal
namespace Sylvanite
open Quantum

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
/-- Programs the entries of a table, oldest first. -/
def progAll : Log Q R → Comp (AP R) APR Unit
  | [] => pure ()
  | e :: E => progAll E >>= fun _ => progP e.1 e.2

end Quantum

namespace ProofSys
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit}

/-- The simulator as a program that reads and programs the oracle. -/
abbrev Sim.Code (X : P.Sim) := St → Ctx → X.Chal → X.Z → Comp (AP P.R) APR (Option P.Proof)

end ProofSys
end Sylvanite
