import Sylvanite.Spec.Math.Uc.QRuns
import Sylvanite.Spec.Math.Uc.QMixPassCopy
import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Quantum.PrfVal
/-! The transformer `Phys.memo`, which remembers one call and its answer. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Ω Ω' C Y σ : Type} {RΩ : Ω → Type} {R' : Ω' → Type} {RC : C → Type} {RY : Y → Type} {M : Reg Ω}
/-- `Ψ`, except that a call in `p` that equals the last call in `p` gets the same answer and is not made again. -/
noncomputable def Phys.memo (Ψ : Phys RΩ R' M C RC Y RY) (p : C → Prop) : Phys RΩ R' M C RC Y RY :=
  { Ψ with
    σ := Option (Σ x, RC x) × Ψ.σ
    init := (none, Ψ.init)
    query := fun q s => (s.1, ·) <$> Ψ.query q s.2
    call := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$> (reuse p x s.1).sim Ψ.call s.2
    query_local := fun q s K h => (Ψ.query_local q s.2 K h).map _
    call_local := fun _ _ K => (Prog.Commutes.sim (Ψ.call_local · · K) ..).map _ }

end Sylvanite.Quantum
