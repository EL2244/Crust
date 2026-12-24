import Adaptive.Many
import Adaptive.Top
import Model.PM.Defs
/-! The reductions for the strong form. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.AG E2E.PM E2E.Fig Spec
noncomputable section

/-- The signatures as one string. -/
def pack (o : Many) : Forgery := (o.1, o.2.1, o.2.2.flatten)
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : AdvA (Cmd XQ) Many) (z : Size)
def callersM (G : End) : Nat → Env → Adv2 :=
  callers (simP K) simB codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false G (advF code room W (A.map pack))
def reduceM : RedM := let F := koAllM a1025 z.cap.blk z.g (callersM code room W A z (many (z.n + 1)))
  ⟨⟨distM F, solveM F, kemOf W z (advF code room W (A.map pack))⟩, sisM F⟩
def reduceB : RedA := reduce code room W (A.map pack) z
def reduceC : (Mat → List Fields.Fq → Dist Sis) × KemA :=
  (sisOne z.cap.blk z.g (callersM code room W A z single), kemOf W z (advF code room W (A.map pack)))
end
end Threshold.Moulin.Adaptive
