import Graupel.Proof.Tamper.Drift
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop Graupel.Rejection
/-! # Graupel after a tampered key generation: the move of Γ meets what the hops below the table use -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Graupel.Proof Graupel.Proof.Sign

theorem Turning.weight_le {c : Challenge} (hc : GoodChallenge c) (i) : |(autocorrelation c i : ℝ)| ≤ 12 := Gamma.weight_le hc i
/-- The sum of the autocorrelation against a short move, by the Cauchy-Schwarz inequality. -/
theorem Turning.near_le {c : Challenge} (hc : GoodChallenge c) (d : Near) : |∑ i, (autocorrelation c i : ℝ) * d.1 i| ≤ 136 * 11900 := by
  have near : ∑ i, (d.1 i : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2
  have few : ∑ i, (autocorrelation c i : ℝ) ^ 2 ≤ 128 * 12 ^ 2 := (Finset.sum_le_card_nsmul _ _ (12 ^ 2) fun i _ =>
    sq_le_sq' (abs_le.1 (Turning.weight_le hc i)).1 (abs_le.1 (Turning.weight_le hc i)).2).trans_eq (by simp)
  refine abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by norm_num)
  exact (mul_le_mul few near (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans (by norm_num)
theorem turn : Turn moving Near.real where
  near d s γ h γ' h' := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h'
    exact Phase.moved_near h d
  forgets d s P := by
    refine le_of_eq_of_le (congrArg _ (funext fun γ => ?_))
      (Phase.drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) Phase.rates d (gammaCentre s) P)
    refine (avg_pure ..).trans (congrArg (Gamma.worth _ _ P · 0) (funext fun i => ?_))
    simp only [Phase.drifted, Pi.add_apply, Int.cast_add]
    ring
  tilt d c hc := (Turning.near_le hc d).trans (by norm_num)
end Graupel.Tamper.Strong
