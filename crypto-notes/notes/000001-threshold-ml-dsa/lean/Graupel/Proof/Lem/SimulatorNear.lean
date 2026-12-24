import Graupel.Proof.GPlanWitRun
import Graupel.Proof.HeadMain
open Graupel.Proof Graupel.Rejection
noncomputable section
namespace Graupel.Lem.Rejection
open Classical Finset
open Mldsa.LawG.VG
set_option maxRecDepth 100000

theorem bound14 : Gate.bounds Head.scale 14 = 1 / 2 ^ 35 := by
  simp only [Gate.bounds, Cof]; norm_num [Gate.consts]

theorem density_pos (l : Fin P4) : 0 < bandDensity signingPlan lowBand bandDamping l := by
  obtain ⟨ok, -, -⟩ := Plan.concluded Head.certified Plan.Wit.zero_keyed Plan.Wit.zero_rounded
  exact ok.P0 0 ⟨_, Sign.cok_chal⟩ l

theorem density_sum : ∑ l : Fin P4, bandDensity signingPlan lowBand bandDamping l = 1 := by
  obtain ⟨ok, -, -⟩ := Plan.concluded Head.certified Plan.Wit.zero_keyed Plan.Wit.zero_rounded
  exact ok.Ps 0 ⟨_, Sign.cok_chal⟩

theorem density_one : ∑ l : Fin P4, ENNReal.ofReal (bandDensity signingPlan lowBand bandDamping l) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => (density_pos l).le, density_sum, ENNReal.ofReal_one]

theorem vd_eq : valueDistribution = bandDistribution lowBand bandDamping := rfl

theorem valueNearUniform : ValueNearUniform := fun v => by
  have d := (Head.certified.2.damped v).trans_eq bound14
  have e : bandDensity signingPlan lowBand bandDamping v =
      (1 + lowBand.eval P4 bandDamping v) / P4 := by unfold bandDensity; rfl
  rw [vd_eq, Plan.labels_apply lowBand bandDamping density_one v, e]
  have t : (0 : ℝ) < P4 := by norm_num [P4]
  obtain ⟨a, b⟩ := abs_le.1 d
  exact ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) t.le),
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) t.le)⟩
end Graupel.Lem.Rejection
