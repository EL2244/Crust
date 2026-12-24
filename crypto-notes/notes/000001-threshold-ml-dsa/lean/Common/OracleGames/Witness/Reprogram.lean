import Common.OracleGames.Proof.ReprogramLaw
import Common.Oracle
import Common.Prog
/-! # The game Reprogram: a witness and controls for the bound -/
noncomputable section
namespace Common.Reprogram
open Classical Function

theorem probe_false : law false probe (fun _ => none) = .pure true := by
  simp only [probe, law, Bool.false_eq_true, if_false, update_self, PMF.bind_const, beq_self_eq_true]
theorem probe_true : law true probe (fun _ => none) true = 1 / 2 := by
  simp only [probe, law, PMF.pure_bind, if_true, update_self, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    PMF.uniformOfFintype_apply, Fintype.card_bool, PMF.pure_apply]
  simp only [Nat.cast_ofNat, one_div]
  norm_num
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
theorem probe_gap : gap probe = 1 / 2 := by
  simp only [gap, chance, probe_false, probe_true, PMF.pure_apply, if_true]
  norm_num

theorem witness : Witness := by
  refine ⟨?_, ?_, probe_gap⟩
  · simp [probe, Law.Calls]
  · exact fun _ => ⟨Nat.one_pos, fun _ => PMF.coe_le_one _ _, fun _ _ _ => trivial⟩
theorem controls : Controls := by
  refine ⟨?_, ?_, fun h => ?_, ?_, ?_, ?_⟩
  · simp [probe, Law.Calls]
  · simp [probe, Sets]
  · have := (h false).2.1 false
    rw [PMF.pure_map, PMF.pure_apply, if_pos rfl, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  all_goals rw [probe_gap]; norm_num
end Common.Reprogram
