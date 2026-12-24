import Sylvanite.Spec.Math.Privacy.Numeric
import Sylvanite.Spec.Math.Protocol.ConcreteLaws
import Sylvanite.Spec.Math.Nizk.Client
import Sylvanite.Spec.Instance
/-!
# The condition that the suite's ladders and projection sizes are those the privacy constants describe, and that the sampler theorems cover every call
-/

namespace Sylvanite.Privacy

open scoped ENNReal
open Sample Nizk

variable {P : Params} {C : Sylvanite.Consts P} {pc : Privacy.Consts}

/-- The suite's ladders and projection sizes are those that the privacy constants describe, and
the sampler theorems cover every call. -/
structure Matches (C : Sylvanite.Consts P) (pc : Privacy.Consts) : Prop where
  blind : C.BlindFits
  y0 : C.GaussFits C.ladY0 C.J0
  y1 : C.GaussFits C.ladY1 C.J1
  W : C.ladβ.W = pc.Wβ ∧ C.ladR.W = pc.Wr ∧ C.ladW.W = pc.Ww ∧ C.ladY0.W = pc.Wy ∧
    C.ladY1.W = pc.Wy'
  κ : C.κβ = pc.κ
  J : C.J0 = pc.J ∧ C.J1 = pc.J'

end Sylvanite.Privacy
