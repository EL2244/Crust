import NunatakCores.Statement.Online
import Common.Ladder.Main
/-! # The bound in numbers, and at the key's own instance -/
noncomputable section
namespace NunatakCores
open Finset Common

theorem ownInstance (h : Widens) : OwnInstance := fun p D => by rw [h p]; exact Ladder.Main.convolution.2 _ _ _ D
set_option exponentiation.threshold 600 in
theorem inNumbers (h : Unforgeable) : InNumbers := by
  intro p Q A h' m ε ok calls hQ hh hm small
  refine (h p Q A h' m ok calls).trans ?_
  have sum : ∑ k ∈ range Q, (World.rom.mlwe p.mask (detach Q A false k) - World.rom.mlwe p.mask (detach Q A true k) +
      World.rom.mlwe p.mask (swap Q A k)) ≤ ∑ _k ∈ range Q, 3 * ε := sum_le_sum fun k hk => by
    obtain ⟨a, b⟩ := small k (mem_range.1 hk)
    linarith [(abs_le.1 (a false)).2, (abs_le.1 (a true)).1]
  rw [sum_const, card_range, nsmul_eq_mul] at sum
  have q : (Q : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have n : (h' : ℝ) + 13 * (m + 2) ≤ 2 ^ 129 := by
    have a : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
    have b : (m : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hm
    linarith
  have n0 : (0 : ℝ) ≤ h' + 13 * (m + 2) := by positivity
  simp only [bound]
  generalize (h' : ℝ) + 13 * (m + 2) = x at *
  have e1 : Q * x / 2 ^ 4604 ≤ 1 / 2 ^ 300 := by
    have : (2 : ℝ) ^ 496 ≤ 2 ^ 4604 := pow_le_pow_right₀ one_le_two (by norm_num)
    calc Q * x / 2 ^ 4604 ≤ 2 ^ 67 * 2 ^ 129 / 2 ^ 496 := by gcongr
      _ = _ := by norm_num
  have e2 : (Q : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 232 := by
    calc (Q : ℝ) / 2 ^ 299 ≤ 2 ^ 67 / 2 ^ 299 := by gcongr
      _ = _ := by norm_num
  have e3 : x ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 255 := by
    calc x ^ 2 / 2 ^ 513 ≤ (2 ^ 129) ^ 2 / 2 ^ 513 := by gcongr
      _ = _ := by norm_num
  have e4 : (1 : ℝ) / 2 ^ 300 + 1 / 2 ^ 232 + 1 / 2 ^ 255 + 1 / 2 ^ 512 ≤ 1 / 2 ^ 231 := by norm_num
  generalize Q * x / 2 ^ 4604 = z at *
  linarith
end NunatakCores
