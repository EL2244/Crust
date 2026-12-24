import Target.RedDef
import Target.InjDef
/-! Inverse maps. -/
namespace MlDsa.Target
open Classical
variable {K V : Type} {ι : K → V} {b : V → Option K}
theorem Inverse.one (h : Inverse ι b) (k k' : K) (e : ι k = ι k') : k = k' :=
  Option.some.inj (((h k _).2 e).symm.trans ((h k' _).2 rfl))
end MlDsa.Target
