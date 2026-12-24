import Sylvanite.Spec.Final.RedAll
import Sylvanite.Spec.Final.Lazy
namespace Sylvanite.Final

/-- The reductions applied to the adversary that answers the strings set aside itself. -/
noncomputable def Reductions.own {Z Leak} (red : Reductions Z Leak) : Reductions Z Leak :=
  red.after ownSpare

end Sylvanite.Final
