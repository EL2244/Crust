import Faest.Proof.PadmLink
import Faest.Spec.Instances
namespace Faest
namespace Padm
theorem chk_em256f : 2 ^ ParamSet.em256f.params.lam ≤ bound ParamSet.em256f.params 17 8 4 * 2 ^ 20 := by
  decide +kernel
end Padm
end Faest
