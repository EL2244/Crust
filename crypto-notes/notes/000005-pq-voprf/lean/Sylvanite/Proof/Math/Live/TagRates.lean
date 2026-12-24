import Sylvanite.Proof.Math.Live.LiftSuites
import Sylvanite.Proof.Math.Live.RateDefs
/-! How often the tag hash fails. Written by tools/gen/live_lift.py. -/
open ENNReal
namespace Sylvanite.Suites
open Live Privacy
set_option maxRecDepth 8000

theorem P192T_tagFails : suite_P192T.TagFails (2 ^ 121)⁻¹ :=
  (Pr_toH_none P192T (Pr_lift_long P192T_moments (by decide +kernel) 37 (by decide +kernel))).trans
    (tries_le (by decide +kernel) (by decide +kernel) rfl)

theorem V192_tagFails : suite_V192.TagFails (2 ^ 448)⁻¹ :=
  (Pr_toH_none V192 (Pr_le_one _ _)).trans (by simp [show V192.e = 0 from rfl])

theorem V192T_tagNever : suite_V192T.TagFails 0 :=
  (Nizk.Pr_eq_zero _ (toH_ne_none V192T fun μ =>
    (V192T_short μ).trans (Int.ofNat_le.2 (by decide +kernel)))).le

theorem V192T_tagFails : suite_V192T.TagFails (2 ^ 448)⁻¹ := V192T_tagNever.trans zero_le

theorem B192_tagFails : suite_B192.TagFails (2 ^ 448)⁻¹ :=
  (Pr_toH_none B192 (Pr_le_one _ _)).trans (by simp [show B192.e = 0 from rfl])

end Sylvanite.Suites
