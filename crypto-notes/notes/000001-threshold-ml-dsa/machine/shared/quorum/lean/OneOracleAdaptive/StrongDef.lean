import Adaptive.ManyTDef
/-! The reductions of the strong form, which drop an output of more than n + 1 signatures. -/
namespace Threshold.Moulin.OneOracle
open Skel E2E E2E.AX E2E.AC E2E.AG E2E.PM E2E.Fig Spec Adaptive
noncomputable section

def short (l : Nat) (o : Bytes × Bytes) : Bytes × Bytes := if (cutS o.2).length ≤ l then o else (o.1, [])
def cutOf (W : Num → Com) (z : Size) (B : RAdvA K (Key × Bytes × Bytes)) : RedM :=
  let F := koAllM a1025 z.cap.blk z.g fun j E =>
    (callers (simP K) simB codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false (many (z.n + 1)) B j E).map (short (z.n + 1))
  ⟨⟨distM F, solveM F, kemOf W z B⟩, sisM F⟩
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def cutM (A : AdvA (Cmd XQ) Many) (z : Size) : RedM := cutOf W z (advF code room W (A.map pack))
def cutMT (C : Clock) (A : AdvA (Timed XQ) Many) (z : Size) : RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA :=
  (cutOf W z (clockedA C.model (advLT code room C W A fun o x => forgery (pack o) x.s)), (reduceMT code room W C A z).2)
end
end Threshold.Moulin.OneOracle
