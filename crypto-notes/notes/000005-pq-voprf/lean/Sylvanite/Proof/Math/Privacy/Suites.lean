import Sylvanite.Spec.Math.Privacy.Suites
import Sylvanite.Proof.Math.Privacy.Numeric
import Sylvanite.Proof.Math.PkCert.SuiteTables
import Sylvanite.Proof.Math.PkCert.Privacy
import Sylvanite.Proof.Math.Protocol.Suites
/-! The privacy constants of each suite. Written by tools/gen/privacy.py; do not edit. -/
namespace Sylvanite.Privacy
open Math.PkCert
set_option maxRecDepth 4096

theorem fits_P192T : cP192T.Fits Suites.P192T where
  ok := by decide +kernel
  shortOk := by decide +kernel
  t2 := Suites.nsq_t256
  τ := (Suites.p192t_fits Suites.P192T rfl rfl rfl
    fun i => congrFun (Neg.coeff_ofCoeff _) i).norm_tz_le fun k hk => by
      have : (Suites.p192t.tt k : ℝ) ≤ 89567584 := by exact_mod_cast Suites.tt256_max k hk
      refine this.trans (le_of_eq ?_); norm_num [cP192T]

theorem fits_V192 : cV192.Fits Suites.V192 where
  ok := by decide +kernel
  shortOk := by decide +kernel
  t2 := Suites.nsq_t64
  τ := (Suites.v192_fits Suites.V192 rfl rfl rfl
    fun i => congrFun (Neg.coeff_ofCoeff _) i).norm_tz_le fun k hk => by
      have : (Suites.v192.tt k : ℝ) ≤ 1977971471617 := by exact_mod_cast Suites.tt64_max k hk
      refine this.trans (le_of_eq ?_); norm_num [cV192]

theorem fits_V192T : cV192T.Fits Suites.V192T where
  ok := by decide +kernel
  shortOk := by decide +kernel
  t2 := Suites.nsq_t64
  τ := (Suites.v192t_fits Suites.V192T rfl rfl rfl
    fun i => congrFun (Neg.coeff_ofCoeff _) i).norm_tz_le fun k hk => by
      have : (Suites.v192t.tt k : ℝ) ≤ 1977971471617 := by exact_mod_cast Suites.tt64_max k hk
      refine this.trans (le_of_eq ?_); norm_num [cV192T]

theorem fits_B192 : cB192.Fits Suites.B192 where
  ok := by decide +kernel
  shortOk := by decide +kernel
  t2 := Suites.nsq_t64
  τ := (Suites.b192_fits Suites.B192 rfl rfl rfl
    fun i => congrFun (Neg.coeff_ofCoeff _) i).norm_tz_le fun k hk => by
      have : (Suites.b192.tt k : ℝ) ≤ 1977971471617 := by exact_mod_cast Suites.tt64_max k hk
      refine this.trans (le_of_eq ?_); norm_num [cB192]

end Sylvanite.Privacy
