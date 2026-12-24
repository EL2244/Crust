import Sylvanite.Proof.Math.Live.LiftTail
import Sylvanite.Proof.Math.Privacy.Suites
import Sylvanite.Proof.Math.Protocol.Instances
/-! How often the lifted PRF keys are too long. Written by tools/gen/live_lift.py. -/
open ENNReal
namespace Sylvanite.Suites
open Live Privacy
set_option maxRecDepth 8000

theorem P192T_moments : LiftMoments P192T :=
  liftMoments rfl rfl (fun i => congrFun (Neg.coeff_ofCoeff _) i) fun i => congrFun (Neg.coeff_ofCoeff _) i

theorem P192T_group2 : Pr (piPMF fun _ : P192T.Blk => suite_P192T.Dk)
    (fun k => (1957 : ℤ) < Neg.nsqV fun b => P192T.short (k b)) ≤ ENNReal.ofReal (146741 / 10 ^ 6) :=
  (Pr_lifts_long P192T_moments (by decide +kernel) (F := 1957) 36 (by decide +kernel)).trans
    (ofReal_rat_le (r := 146741 / 10 ^ 6) (by decide +kernel) (by norm_num))

theorem V192_short (μ) : Neg.nsq (V192.short μ) ≤ (30181480 : ℕ) :=
  nsq_short_le_nat V192 (τn := 1977971471617) (fun ω hω => (fits_V192.τ ω hω).trans_eq (by norm_num [cV192]))
    (by decide +kernel) μ

theorem V192_group2 : Pr (piPMF fun _ : V192.Blk => suite_V192.Dk)
    (fun k => (30181480 : ℤ) < Neg.nsqV fun b => V192.short (k b)) ≤ ENNReal.ofReal (0 / 10 ^ 6) :=
  (never_long V192_short (by decide +kernel) _).trans_le zero_le

theorem V192T_short (μ) : Neg.nsq (V192T.short μ) ≤ (30181480 : ℕ) :=
  nsq_short_le_nat V192T (τn := 1977971471617) (fun ω hω => (fits_V192T.τ ω hω).trans_eq (by norm_num [cV192T]))
    (by decide +kernel) μ

theorem V192T_group2 : Pr (piPMF fun _ : V192T.Blk => suite_V192T.Dk)
    (fun k => (60362960 : ℤ) < Neg.nsqV fun b => V192T.short (k b)) ≤ ENNReal.ofReal (0 / 10 ^ 6) :=
  (never_long V192T_short (by decide +kernel) _).trans_le zero_le

theorem B192_short (μ) : Neg.nsq (B192.short μ) ≤ (30181480 : ℕ) :=
  nsq_short_le_nat B192 (τn := 1977971471617) (fun ω hω => (fits_B192.τ ω hω).trans_eq (by norm_num [cB192]))
    (by decide +kernel) μ

theorem B192_group2 : Pr (piPMF fun _ : B192.Blk => suite_B192.Dk)
    (fun k => (30181480 : ℤ) < Neg.nsqV fun b => B192.short (k b)) ≤ ENNReal.ofReal (0 / 10 ^ 6) :=
  (never_long B192_short (by decide +kernel) _).trans_le zero_le

end Sylvanite.Suites
