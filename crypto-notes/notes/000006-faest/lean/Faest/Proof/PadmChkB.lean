import Faest.Proof.PadmLink
import Faest.Spec.Instances
namespace Faest
namespace Padm
theorem chk_f256f : 2 ^ ParamSet.f256f.params.lam ≤ bound ParamSet.f256f.params 17 8 4 * 2 ^ 20 := by
  decide +kernel
end Padm
end Faest
