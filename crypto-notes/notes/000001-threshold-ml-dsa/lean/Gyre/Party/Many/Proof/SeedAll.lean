import Gyre.Party.Many.Proof.RuleAll
import Common.OracleGames.Main
import Common.Tools.Calls
/-! # Seeds against classical calls, from the form by rules -/
namespace Gyre.Party.Many.Seeds
open Common
open Gyre.Party.Many.Drawn (masses guessed)

theorem seedsEach : Drawn.SeedsEach := by
  intro p κ K H E Ends dec wide NG N 𝒜 Q a hN ha hc
  have one (k μ) := (games.2.2.2.2.2.2.2.2.2.1.2.1 _ _ _ (· matches .hash _) (𝒜 k) Q 1 0 μ (hc k).1.law).2.1
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero] at one
  have z (i) : 0 ≤ masses K a i := by fin_cases i <;> simp only [masses] <;> simp <;> positivity
  have h := Lifted.seedsByEach p κ K H E Ends dec wide NG N 𝒜 a 0 (fun i => Q * masses K a i) hN (fun k n => (ha k n).law) (fun i => ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (z i)⟩)
    fun k => ⟨(hc k).2.law, one k _, one k _, one k _⟩
  have e : Q * masses K a 0 + Q * masses K a 1 + Q * masses K a 2 + guessed p K 0 a + p.N * Q / 2 ^ 512 = guessed p K Q a := by
    show (Q : ℝ) * (K / 2 ^ 512) + Q * (2 * a / 2 ^ 512) + Q * (2 * a / 2 ^ 512 + 128 / 2 ^ 256) + _ + _ = _
    unfold guessed; generalize (2 : ℝ) ^ 512 = x; generalize (2 : ℝ) ^ 256 = y; push_cast; ring
  have g₀ : 0 ≤ guessed p K 0 a := by unfold guessed; positivity
  have n (i) : 0 ≤ Q * masses K a i := mul_nonneg (Nat.cast_nonneg _) (z i)
  simp only [Near, Pi.zero_apply, add_zero] at h
  refine ((Real.sqrt_le_sqrt_iff (add_nonneg (Env.pr_nonneg _ _) (by linarith [n 0, n 1, n 2]))).1 h).trans ?_
  rw [← e]
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
/-- Under `2 ^ 64` moves in all are under `2 ^ 64` deliveries to each process. -/
theorem spread_of {p} {𝒜 : Adversary p} {a : ℕ} (ha : a < 2 ^ 64) (h : ∀ k, (𝒜 k).Calls (fun x => !(x matches .hash _)) a) : Spread 𝒜 := fun k n =>
  ((h k).of_le fun x hx => by cases x <;> first | rfl | cases hx).mono (by omega)
theorem seeds : Drawn.Seeds := fun p κ K H E Ends dec wide NG N 𝒜 Q a hN ha hc =>
  seedsEach p κ K H E Ends dec wide NG N 𝒜 Q a hN (spread_of ha fun k => (hc k).2) hc
end Gyre.Party.Many.Seeds
