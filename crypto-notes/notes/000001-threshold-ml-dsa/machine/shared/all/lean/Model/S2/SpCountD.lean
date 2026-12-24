import Model.S2.SpBase
import Model.TS.EnE
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1}

def cs : TS.SQ K → Nat | .gam _ => 1 | .box _ q => q.isCall + 1 | _ => 0
def StmtSize (K : Kem1) (B : Nat) : Prop := ∃ I : Sh K → Prop, I {} ∧
  ∀ (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (σ : Sh K) (q : RCmd K) (x : SB K), I σ →
    PG.BI cs (fun r => I r.1.2) (TS.sctrl cd U cap E np nk cm named σ q x) (2 * q.isRo + B * q.isMsg)

end E2E.S2.Sp
