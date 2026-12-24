import Gyre.Party.Quantum.Proof.SeedAll
import Common.OracleGames.Main
import Common.Tools.Calls
/-! # Seeds against classical calls, from the form by rules -/
namespace Gyre.Party.Seeds
open Common Gyre.Party.Drawn

theorem seeds : Drawn.Seeds := by
  intro p κ H E Ends wide NG N 𝒜 Q a hN ha hc
  have one (k μ) := (games.2.2.2.2.2.2.2.2.2.1.2.1 _ _ _ (· matches .hash _) (𝒜 k) Q 1 0 μ (hc k).1.law).2.1
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero] at one
  have z (i) : 0 ≤ masses p a i := by fin_cases i <;> simp only [masses] <;> simp <;> positivity
  have h := Lifted.seedsBy p κ H E Ends wide NG N 𝒜 a 0 (fun i => Q * masses p a i) hN ha (fun i => ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (z i)⟩)
    fun k => ⟨(hc k).2.law, one k _, one k _, one k _⟩
  have e : Q * masses p a 0 + Q * masses p a 1 + Q * masses p a 2 + guessed p 0 a = guessed p Q a := by
    show (Q : ℝ) * (p.N / 2 ^ 512) + Q * (2 * a / 2 ^ 512) + Q * (2 * a / 2 ^ 512 + 1 / 2 ^ 256) + _ = _
    unfold guessed; generalize (2 : ℝ) ^ 512 = x; generalize (2 : ℝ) ^ 256 = y; push_cast; ring
  simp only [Near, Pi.zero_apply, add_zero, e] at h
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (Env.pr_nonneg _ _) (by unfold guessed; positivity))).1 h
end Gyre.Party.Seeds
