import Sylvanite.Spec.Math.Cost.SampGaussSuites
import Sylvanite.Proof.Math.Cost.SampGauss
import Sylvanite.Proof.Math.Protocol.Instances
/-! The constants of the reductions' Gaussian sampler. Written by tools/gen/gauss.py. -/
set_option maxRecDepth 8000
namespace Sylvanite.Cost
open Suites Nizk

theorem gaussOk_P192T : GaussOk consts_P192T.ladG.W.toNat gaussB_P192T gaussC_P192T
    2135987030988751049671990573504536578734931760003845001706787400919530182713547222167799749576801
    2135987030988751049671990573504536578734931760003845001706787400919530182713547222167799749576803 = true := by decide +kernel

theorem pkHides_P192T {cR} (h : suite_P192T.PkHides (KeyCfg.sim keyCfg_P192T_ok consts_P192T.hashes)
    (consts_P192T.simZ keyCfg_P192T_ok) (maskLoss cR)) :
    suite_P192T.PkHides (KeyCfg.sim keyCfg_P192T_ok consts_P192T.hashes)
      (gaussZ P192T.q keyCfg_P192T.J gaussC_P192T gaussB_P192T).dist (execLoss cR) :=
  pkHides consts_P192T _ h (by decide +kernel) gaussOk_P192T (by decide +kernel)

theorem gaussOk_V192 : GaussOk consts_V192.ladG.W.toNat gaussB_V192 gaussC_V192
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504739
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504741 = true := by decide +kernel

theorem pkHides_V192 {cR} (h : suite_V192.PkHides (KeyCfg.sim keyCfg_V192_ok consts_V192.hashes)
    (consts_V192.simZ keyCfg_V192_ok) (maskLoss cR)) :
    suite_V192.PkHides (KeyCfg.sim keyCfg_V192_ok consts_V192.hashes)
      (gaussZ V192.q keyCfg_V192.J gaussC_V192 gaussB_V192).dist (execLoss cR) :=
  pkHides consts_V192 _ h (by decide +kernel) gaussOk_V192 (by decide +kernel)

theorem gaussOk_V192T : GaussOk consts_V192T.ladG.W.toNat gaussB_V192T gaussC_V192T
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504739
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504741 = true := by decide +kernel

theorem pkHides_V192T {cR} (h : suite_V192T.PkHides (KeyCfg.sim keyCfg_V192T_ok consts_V192T.hashes)
    (consts_V192T.simZ keyCfg_V192T_ok) (maskLoss cR)) :
    suite_V192T.PkHides (KeyCfg.sim keyCfg_V192T_ok consts_V192T.hashes)
      (gaussZ V192T.q keyCfg_V192T.J gaussC_V192T gaussB_V192T).dist (execLoss cR) :=
  pkHides consts_V192T _ h (by decide +kernel) gaussOk_V192T (by decide +kernel)

theorem gaussOk_B192 : GaussOk consts_B192.ladG.W.toNat gaussB_B192 gaussC_B192
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504739
    2135987035920845744920354846791687875488508939845377449610412738364247037575463089707849741504741 = true := by decide +kernel

theorem pkHides_B192 {cR} (h : suite_B192.PkHides (KeyCfg.sim keyCfg_B192_ok consts_B192.hashes)
    (consts_B192.simZ keyCfg_B192_ok) (maskLoss cR)) :
    suite_B192.PkHides (KeyCfg.sim keyCfg_B192_ok consts_B192.hashes)
      (gaussZ B192.q keyCfg_B192.J gaussC_B192 gaussB_B192).dist (execLoss cR) :=
  pkHides consts_B192 _ h (by decide +kernel) gaussOk_B192 (by decide +kernel)

end Sylvanite.Cost
