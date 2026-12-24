import Faest.Proof.PadmLink
import Faest.Spec.Instances
namespace Faest
namespace Padm
theorem chk_f128s : 2 ^ ParamSet.f128s.params.lam ≤ bound ParamSet.f128s.params 0 9 5 * 2 ^ 20 := by
  decide +kernel
theorem chk_f128f : 2 ^ ParamSet.f128f.params.lam ≤ bound ParamSet.f128f.params 0 7 4 * 2 ^ 20 := by
  decide +kernel
theorem chk_f192s : 2 ^ ParamSet.f192s.params.lam ≤ bound ParamSet.f192s.params 0 10 5 * 2 ^ 20 := by
  decide +kernel
theorem chk_f192f : 2 ^ ParamSet.f192f.params.lam ≤ bound ParamSet.f192f.params 16 8 4 * 2 ^ 20 := by
  decide +kernel
theorem chk_f256s : 2 ^ ParamSet.f256s.params.lam ≤ bound ParamSet.f256s.params 0 10 5 * 2 ^ 20 := by
  decide +kernel
theorem chk_em128s : 2 ^ ParamSet.em128s.params.lam ≤ bound ParamSet.em128s.params 0 9 5 * 2 ^ 20 := by
  decide +kernel
theorem chk_em128f : 2 ^ ParamSet.em128f.params.lam ≤ bound ParamSet.em128f.params 0 7 4 * 2 ^ 20 := by
  decide +kernel
theorem chk_em192s : 2 ^ ParamSet.em192s.params.lam ≤ bound ParamSet.em192s.params 0 10 5 * 2 ^ 20 := by
  decide +kernel
theorem chk_em192f : 2 ^ ParamSet.em192f.params.lam ≤ bound ParamSet.em192f.params 0 8 4 * 2 ^ 20 := by
  decide +kernel
theorem chk_em256s : 2 ^ ParamSet.em256s.params.lam ≤ bound ParamSet.em256s.params 0 9 6 * 2 ^ 20 := by
  decide +kernel
end Padm
end Faest
