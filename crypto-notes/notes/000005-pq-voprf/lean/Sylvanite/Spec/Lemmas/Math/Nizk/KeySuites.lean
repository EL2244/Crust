import Sylvanite.Spec.Math.Nizk.KeySuites
/-! The four configurations of the key proof meet `Ok`. -/
namespace Sylvanite.Nizk
open Suites

theorem keyCfg_P192T_ok : keyCfg_P192T.Ok 202 235 :=
  keyLayout_P192T.cfg_ok keyFits_P192T (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) numB_P192T Math.Projection.sound_P192T_guard (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem keyCfg_V192_ok : keyCfg_V192.Ok 202 433 :=
  keyLayout_V192.cfg_ok keyFits_V192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) numB_V192 Math.Projection.sound_V192_guard (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem keyCfg_V192T_ok : keyCfg_V192T.Ok 202 433 :=
  keyLayout_V192T.cfg_ok keyFits_V192T (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) numB_V192T Math.Projection.sound_V192T_guard (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem keyCfg_B192_ok : keyCfg_B192.Ok 202 433 :=
  keyLayout_B192.cfg_ok keyFits_B192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) numB_B192 Math.Projection.sound_B192_guard (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Sylvanite.Nizk
