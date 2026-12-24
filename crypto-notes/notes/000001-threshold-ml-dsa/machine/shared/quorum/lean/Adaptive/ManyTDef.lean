import Adaptive.ManyT
import Adaptive.ManyDef
import Adaptive.TDef
/-! The reductions for the strong form with a clock. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.AX E2E.AC E2E.AG E2E.PM E2E.Fig Spec
noncomputable section

/-- The three reductions for a forger B in the typed game. -/
def threeOf (W : Num → Com) (z : Size) (B : RAdvA K (Key × Bytes × Bytes)) : RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA :=
  let T := fun G => callers (simP K) simB codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false G B
  let F := koAllM a1025 z.cap.blk z.g (T (many (z.n + 1)))
  (⟨⟨distM F, solveM F, kemOf W z B⟩, sisM F⟩, redOf (simP K) simB W z B, sisOne z.cap.blk z.g (T single), kemOf W z B)
def reduceMT (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock) (A : AdvA (Timed XQ) Many)
    (z : Size) := threeOf W z (clockedA C.model (advLT code room C W A fun o x => forgery (pack o) x.s))
end
end Threshold.Moulin.Adaptive
