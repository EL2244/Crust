import MoulinCores.Statement.Engine.Specified
import MoulinCores.Proof.Engine.Runs.Numbers
import SeedEngine.Setup.Main

/-! # The errors of set-up and engine at size -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame.Supply
set_option exponentiation.threshold 700

theorem errorsAtSize_of (link : PerLink) : ErrorsAtSize := by
  intro p F C C' K X z l u m n hF s hl a₁ a₂ hH hk hz apart most η δ cap fresh keys hK hD squares
  have sets : Fintype.card (F.setting C C').Sets ≤ 2 ^ 23 := by
    show Fintype.card (SeedEngine.Sets p.Party p.f) ≤ _
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact hF.sizes.1
  have price : Specified.price K.hash X.profile z { hashes := 0, steps := m, salts := m, tests := m, names := 2 ^ 62 } u m ≤
      3 / 2 ^ 124 + 1 / 2 ^ 128 := by
    have b := Swap.bound_le X link s hl a₁ a₂ cap
    have c : (((⟨u + m, m, m, m, 2 ^ 62⟩ : Setting.Counts).calls (F.setting C C') : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
    have c₀ : (0 : ℝ) ≤ (((⟨u + m, m, m, m, 2 ^ 62⟩ : Setting.Counts).calls (F.setting C C') : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu : (u : ℝ) ≤ 2 ^ 128 := by exact_mod_cast ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans cap.1
    have hv : ((u + m : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (Nat.le_add_right ..).trans cap.1
    have hm : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast cap.2.1
    simp only [Specified.price, readCost, Nat.zero_add, hk, hz, s.digest, fresh, Nat.cast_pow 2 512, Nat.cast_ofNat]
    rw [Join.bits_ofNat 260] at η
    rw [Join.bits_ofNat 129] at δ
    generalize (((⟨u + m, m, m, m, 2 ^ 62⟩ : Setting.Counts).calls (F.setting C C') : ℕ) : ℝ) = x, bound _ _ _ _ = y,
      ((F.setting C C').perStep : ℝ) * m * z.δ = v at *
    have k₁ : (K.hash.first.keys : ℝ) ≤ 2 := by exact_mod_cast keys
    have k₂ : (z.most : ℝ) ≤ 3 := by exact_mod_cast most
    have k₃ : (Fintype.card (F.setting C C').Sets : ℝ) ≤ 2 ^ 23 := by exact_mod_cast sets
    have k₄ : (z.apart : ℝ) ≤ 1 := by exact_mod_cast apart
    have e₁ : (z.apart : ℝ) * x ^ 2 / 2 ^ 512 ≤ 1 * (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
    have e₂ : 2 * x * z.η ≤ 2 * 2 ^ 128 * (1 / 2 ^ 260) := (mul_le_mul_of_nonneg_left η (by positivity)).trans (by gcongr)
    have e₃ : (m : ℝ) * (u + m) / 2 ^ 512 ≤ 2 ^ 120 * (2 ^ 128 + 2 ^ 120) / 2 ^ 512 := by gcongr
    have e₄ : 6 * ((1 + (K.hash.first.keys : ℝ) + 3 * z.most * Fintype.card (F.setting C C').Sets) * ((u + m : ℕ) + m + m)) ^ 2 / 2 ^ 512 ≤
        6 * ((1 + 2 + 3 * 3 * 2 ^ 23) * (2 ^ 128 + 2 ^ 120 + 2 ^ 120)) ^ 2 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 129 + 1 * (2 ^ 128) ^ 2 / 2 ^ 512 + 2 * 2 ^ 128 * (1 / 2 ^ 260) + 2 ^ 120 * (2 ^ 128 + 2 ^ 120) / 2 ^ 512 +
        6 * ((1 + 2 + 3 * 3 * 2 ^ 23) * (2 ^ 128 + 2 ^ 120 + 2 ^ 120)) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 128 := by norm_num
    linarith
  rw [Join.bits_ofNat 122]
  refine ⟨fun W D G q q' hn hf hF' hq hq' => ?_, fun D G d q hF' hd hq => ?_, fun h => by simp [squares, Specified.Form.squares, h]⟩
  · have b := Setup.atSize K.setup W (Setup.Setting.unhedged D (K.overKem X D G)) q hK hD hn hH (by rwa [Join.bits_ofNat 174] at hf) hq
    have n' : (Fintype.card K.setup.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
    have q₁ : (q' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq'
    have e : ((q' : ℝ) + Fintype.card K.setup.Id) * Fintype.card K.setup.Id / 2 ^ 512 ≤ (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 := by gcongr
    have f : (1 : ℝ) / 2 ^ 125 + (2 ^ 128 + 2 ^ 64) * 2 ^ 64 / 2 ^ 512 + (3 / 2 ^ 124 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 122 := by norm_num
    rw [kemError, Frame.Supply.cost, hF', Join.bits_ofNat 169, mul_one_div, Nat.cast_pow 2 512, Nat.cast_ofNat]
    linarith
  · have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
    have q₁ : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
    have e : (d : ℝ) * (q + d) / 2 ^ 512 + d ^ 2 / 2 ^ 512 ≤ 2 ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr
    have f : (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 + (3 / 2 ^ 124 + 1 / 2 ^ 128) ≤ 1 / 2 ^ 122 := by norm_num
    rw [dealError, Frame.Supply.cost, Specified.dealtCost, hF', hD, Nat.cast_pow 2 512, Nat.cast_ofNat]
    linarith

end MoulinCores.Run
