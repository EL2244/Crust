import Stateless.Held.Statement.Ends
import Stateless.Steps.Witness.Play
import Common.LowBits.Main
import Gyre.Online.Main
/-! # The ends of the bound -/
noncomputable section
namespace Stateless.Held
open Classical Finset Common Common.Regularity Stateless.Steps
open scoped BigOperators

theorem standardKey_of (h : Unique65) : StandardKey := by
  intro P H expandA J N c n L r B pre S hB hL W B' T
  have h₁ := h P H expandA J N c n L B hB hL
  have h₂ := (LowBits.Main.forTypicalKeys H expandA Stock.key L pre S r T fun s hs => Stock.key_short hs).2
  change W.suf65 true L T ≤ W.suf65 false L _ + _ at h₂
  linarith

theorem expect_at {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (g : β → ℝ) (i : ι) :
    𝔼 f : ι → β, g (f i) = 𝔼 b, g b := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i β) (fun f => g (f i)) (fun x => g x.1) fun _ => rfl, ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  refine ⟨fun P N c n L hE hb hN hc hn hL => ?_, fun N hN => ?_⟩
  · have hN : (N : ℝ) ≤ 2 ^ 84 := by exact_mod_cast hN
    have hc : (c : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hc
    have hn : (n : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hn
    have hL : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hL
    have h₀ : (N / 2 ^ 299 : ℝ) ≤ 2 ^ 84 / 2 ^ 299 := by gcongr
    have h₁ : loss P c n ≤ (70 * (2 ^ 128 + 128 * 2 ^ 70) + 1540 * 2 ^ 70) / 2 ^ 256 + 8 * (2 ^ 128 + 128 * 2 ^ 70) ^ 2 / 2 ^ 512 :=
      (Witness.loss_at_256 P hE hb c n).trans (by gcongr)
    have h₂ : (N * L / 2 ^ 25600 : ℝ) ≤ 2 ^ 84 * 2 ^ 64 / 2 ^ 300 :=
      div_le_div₀ (by positivity) (mul_le_mul hN hL (by positivity) (by positivity)) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h₃ : ((3 * n : ℕ) / (q : ℝ) ^ 9 : ℝ) ≤ 3 * 2 ^ 70 / (q : ℝ) ^ 9 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; gcongr
    refine (add_le_add (add_le_add (add_le_add h₀ h₂) h₃) h₁).trans ?_
    norm_num [q]
  · have hN : (N : ℝ) ≤ 2 ^ 84 := by exact_mod_cast hN
    rw [← mul_expect, expect_comm]
    simp only [expect_at fun A => min 1 (7 / 4 * fine A), Fintype.expect_const]
    refine ((mul_le_mul_of_nonneg_left Gyre.Online.small' (by positivity)).trans
      (mul_le_mul_of_nonneg_right hN (by positivity))).trans_eq ?_
    norm_num
end Stateless.Held
