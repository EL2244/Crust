import Model.AR.HrN
import Model.AR.EnE
import Model.AG.Stmt
namespace E2E.AR
open Skel E2E E2E.RO
variable {K : Kem1}

theorem refA_of (St : AllSteps K) : AG.StmtRefA K (fun cd U cap np nk cm named _ A => simR K cd U cap np nk cm named A) :=
  fun cd U cap np nk cm named sm N A => En.rplayA_le St N cd U cap np nk cm named sm A (fun o _ => o) _ _
    fun _ _ o _ _ _ _ H _ => En.end_forged N H o

end E2E.AR
