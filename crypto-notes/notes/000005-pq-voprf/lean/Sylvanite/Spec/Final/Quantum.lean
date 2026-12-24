import Sylvanite.Spec.Final.Model
import Sylvanite.Spec.Quantum
/-! The quantum random-oracle model. -/
namespace Sylvanite.Final
open Quantum

/-- The adversary holds the register `M`, acts on it by instruments, and queries the random oracle
in superposition. Each such query counts as one hash query. -/
noncomputable def qrom {Q : Type} (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] (M : Reg Q) : Model Q R :=
  (rom Q R).extend (E := Op R M) (RE := OpR) (fun e => step Comp.ask (.inl e)) M.init
    fun | .act _ => 0 | .query _ => 1

end Sylvanite.Final
