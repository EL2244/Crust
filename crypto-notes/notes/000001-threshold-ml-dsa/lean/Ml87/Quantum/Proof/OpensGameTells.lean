import Ml87.Common.OracleGames.Proof.CoinCountPure
import Ml87.Quantum.Statement.Tell
import Ml87.Quantum.Proof.HideTop
import Ml87.Quantum.Proof.SquaredTop
import Common.Prog
-- A copy of `Quantum.Proof.OpensGameTells` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Tells from Opens, since Resists and Squared hold at larger values -/
noncomputable section
namespace Quantum.Opened.Game
open Classical Common Common.Tell

theorem sqrt_add_le' (a b : ℝ) : √(a + b) ≤ √a + √b := by
  have ha := Real.sq_sqrt' (x := a); have hb := Real.sq_sqrt' (x := b)
  have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [le_max_left a 0, le_max_left b 0]
/-- The term h μ moves into the factor of sqrt μ. -/
theorem shift_term (d q h : ℕ) (μ γ : ℝ) : 2 * √((1 : ℕ) * d * q) * √μ + √(h * μ + γ) ≤
    2 * (√(d * q) + h) * √μ + √(0 * μ + γ) := by
  have a := sqrt_add_le' (h * μ) γ
  have b : √(h : ℝ) ≤ h := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_self_pow two_ne_zero h⟩
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at a
  have c := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg μ)
  have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Real.sqrt_nonneg μ)
  rw [Nat.cast_one, one_mul, zero_mul, zero_add]
  nlinarith
theorem tellsRule_of (op : OpensRule) : TellsRule := by
  intro Q α R A o stem q d h hA
  refine ⟨⟨by positivity, le_rfl, fun μ hμ Z V C out ok whole hid => ?_⟩, ?_, op Q α R A o stem q d h hA⟩
  · have k := (flaggedHide Q α R A o stem 1 q d h hA).1.2.2 μ hμ Z V C out ok whole hid
    have s := shift_term d q h μ (Hide.chance C false (Hide.playerLaw (asks o) (A.shadow ())) out)
    unfold Near at k ⊢
    rw [add_comm _ (_ * μ)] at k ⊢
    linarith
  · intro Z W σ _ _ _ _ H O T hit s win μ γ hμ same whole few rare
    refine (squaredRule Q α R A o stem 1 q d h hA Z W σ H O T hit s win μ γ hμ same whole few rare).trans ?_
    refine add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (shift_term d q h μ γ) 2)
end Quantum.Opened.Game
