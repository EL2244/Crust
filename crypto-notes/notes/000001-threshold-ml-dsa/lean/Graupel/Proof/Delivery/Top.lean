import Graupel.Proof.Delivery.IdealXTop
import Graupel.Proof.Delivery.Signs
import Graupel.Proof.Delivery.TieCloseAll
import Graupel.Proof.Delivery.TieFresh
import Graupel.Proof.Delivery.TieRun
import Graupel.Proof.Delivery.TieSpread
/-! # Graupel: the hop to the generator's real game, and the rates of its ideal game -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Graupel.Live Graupel.Control

theorem tiedOn : TiedOn := Tie.joinedOn Tie.runs Tie.fresh Tie.spread Close.close
theorem IdealLess.mono {n rate rate' loss} (h : IdealLess n rate loss) (le : rate' ≤ rate) : IdealLess n rate' loss :=
  fun E t p a ne few has st =>
    (mul_le_mul_of_nonneg_right (sub_le_sub_right le _) (pow_nonneg st.1 _)).trans (h E t p a ne few has st)
/-- The ideal game with the chance of a heavy hint as a loss. -/
theorem ideal_upToHint : let found := 1 - (1 - filterRate) ^ 16
    IdealLess 32 (0.4527 * found - 3e-6) heavy ∧ IdealLess 64 (0.4506 * found - 8e-6) heavy ∧
      IdealLess 96 (0.4403 * found - 2.1e-5) heavy ∧ IdealLess 128 (0.4063 * found - 5.3e-5) heavy := by
  obtain ⟨-, -, z32, z64, -, z96, -, z128⟩ := ZTail.sharp_ztails
  obtain ⟨-, n32, n64, n96, n128⟩ := Ideal.narrowOnes
  have g : 0 ≤ 1 - (1 - goodShare) ^ 16 :=
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 goodShare_le_one) (sub_le_self _ goodShare_nonneg))
  rw [← goodShare_eq]
  exact ⟨(Ideal.idealLess_at (by norm_num) Ideal.acceptsAt z32 (Tail.narrowTail_by _) (by norm_num)).mono (by linarith),
    (Ideal.idealLess_at (by norm_num) Ideal.acceptsAt z64 (Tail.narrowTail_by _) (by norm_num)).mono (by linarith),
    (Ideal.idealLess_at (by norm_num) Ideal.acceptsAt z96 (Tail.narrowTail_by _) (by norm_num)).mono (by linarith),
    (Ideal.idealLess_at (by norm_num) Ideal.acceptsAt z128 (Tail.narrowTail_by _) (by norm_num)).mono (by linarith)⟩
/-- The ideal game with no loss. -/
theorem ideal_outright : IdealLess 8 (0.016 * filterRate - 1e-7) 0 ∧ IdealLess 32 (0.0113 * filterRate - 2e-7) 0 ∧
    IdealLess 64 (0.0049 * filterRate - 5e-7) 0 ∧ IdealLess 96 (0.0025 * filterRate - 2e-6) 0 ∧
    IdealLess 128 (0.00078 * filterRate - 4e-6) 0 := by
  obtain ⟨a, b, c, d, e⟩ := Ideal.idealX_rates
  have g := goodShare_nonneg
  rw [← goodShare_eq]
  exact ⟨(IdealLess.of_idealX a).mono (by linarith), (IdealLess.of_idealX b).mono (by linarith),
    (IdealLess.of_idealX c).mono (by linarith), (IdealLess.of_idealX d).mono (by linarith),
    (IdealLess.of_idealX e).mono (by linarith)⟩
end Graupel.Luck
