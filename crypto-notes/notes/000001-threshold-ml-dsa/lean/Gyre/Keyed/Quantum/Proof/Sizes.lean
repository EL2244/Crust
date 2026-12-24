import Gyre.Keyed.Quantum.Statement.Claims
/-! # The terms at 17 of 25 -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Quantum

theorem root_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
theorem chain_le (z : HashChain.Sizes) {ε c δ n m : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ (1 / 2 ^ 161) ^ 2) (c₀ : 0 ≤ c) (c₁ : c ≤ 2 ^ 97) (δ₀ : 0 ≤ δ)
    (δ₁ : δ ≤ 2 ^ 97) (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 97) (m₀ : 0 ≤ m) (m₁ : m ≤ 2 ^ 80) (γ₀ : 0 ≤ z.γ) (γ₁ : z.γ ≤ (1 / 2 ^ 256) ^ 2)
    (ν₁ : ((z.R : ℝ) + z.l) * z.ν + 2 ≤ (2 ^ 10) ^ 2) (ν₂ : (z.ν : ℝ) + 1 ≤ (2 ^ 5) ^ 2) : chainBound z ε c δ n m ≤ 1 / 2 ^ 120 := by
  have a₁ : √((c + n) * z.γ) ≤ 1 / 2 ^ 207 := root_le (by positivity) ((mul_le_mul (add_le_add c₁ n₁) γ₁ γ₀ (by positivity)).trans (by norm_num))
  have a₂ : √(δ * c) ≤ 2 ^ 97 := root_le (by positivity) (by rw [sq]; gcongr)
  have a₃ := root_le (by positivity) h₁
  have a₄ := root_le (by positivity) ν₁
  have a₅ := root_le (by positivity) ν₂
  have b₁ : m * ε ≤ (1 / 2 ^ 121) ^ 2 := (mul_le_mul m₁ h₁ h₀ (by positivity)).trans (by norm_num)
  have a₆ := root_le (by positivity) b₁
  unfold chainBound
  dsimp only
  set A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * √((c + n) * z.γ)) + n * √(z.ν + 1) * √((c + n) * z.γ)
  have hA : A ≤ 1 / 2 ^ 62 := by
    calc A ≤ 2 * 2 ^ 97 * (1 / 2 ^ 161 + 2 ^ 10 * (1 / 2 ^ 207)) + 2 ^ 97 * 2 ^ 5 * (1 / 2 ^ 207) := by unfold A; gcongr
      _ ≤ _ := by norm_num
  have A₀ : 0 ≤ A := by positivity
  have a₇ : √(m * ε + 2 * A * √(m * ε)) ≤ 1 / 2 ^ 62 := root_le (by positivity) (by
    calc _ ≤ (1 / 2 ^ 121) ^ 2 + 2 * (1 / 2 ^ 62) * (1 / 2 ^ 121 : ℝ) := by gcongr
      _ ≤ _ := by norm_num)
  calc _ ≤ (1 / 2 ^ 62 + 1 / 2 ^ 62 : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by norm_num
theorem sizes_hold : Sizes := by
  intro p π q' d h a hN hT hf hr hp hq hd hh ha e₁ x e₃
  have hp : (p.procs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hp
  have hq : (q' : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have ha : (a : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ha
  have hb : busy p = 5832 := by rw [busy, hN]; rfl
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  suffices s : e₁ ≤ 1 / 2 ^ 205 ∧ x ≤ 1 / 2 ^ 31 ∧ e₃ ≤ 1 / 2 ^ 120 by
    refine ⟨s, fun b hb => ?_⟩
    have x₀ : 0 ≤ x := by positivity
    have c₀ : 0 ≤ e₃ := by unfold e₃ chains chainBound; positivity
    have t₁ : 2 * (p.N : ℝ) * a / 2 ^ 256 ≤ 1 / 2 ^ 120 := by
      rw [hN]; calc _ ≤ 2 * ((25 : ℕ) : ℝ) * 2 ^ 64 / 2 ^ 256 := by gcongr
        _ ≤ _ := by norm_num
    have t₂ : (h : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 120 := (div_le_div_of_nonneg_right hh (by positivity)).trans (by norm_num)
    have t₃ : (p.procs : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 120 := by
      rw [div_eq_mul_one_div, e]; calc _ ≤ (2 ^ 64 : ℝ) ^ 2 * (1 / 2 ^ 256) ^ 2 := by gcongr
        _ ≤ _ := by norm_num
    have y₀ : 0 ≤ b + e₃ + 2 * p.N * a / 2 ^ 256 + h / 2 ^ 256 := by positivity
    have x₂ : x ^ 2 ≤ (1 / 2 ^ 31) ^ 2 := pow_le_pow_left₀ x₀ s.2.1 2
    unfold rooted
    nlinarith [Real.sq_sqrt y₀, sq_nonneg (√(b + e₃ + 2 * p.N * a / 2 ^ 256 + h / 2 ^ 256) - x), s.1, s.2.2]
  refine ⟨(min_le_left _ _).trans ?_, ?_, (min_le_left _ _).trans <| chain_le _ (by unfold Late.share; positivity) ?_ (by positivity) (by linarith) (by positivity) (by linarith) (by positivity) ?_
    (by positivity) ?_ (one_div_nonneg.2 (Nat.cast_nonneg _)) ?_ (by
      show ((1 : ℕ) + (3 * (10 + 30) + (p.f + 2) ^ 2 * (3 + 1) : ℕ) : ℝ) * ((p.N + 1) ^ 2 + 2 + 1 : ℕ) + 2 ≤ _
      rw [hN, hf]; norm_num) (by
      show (((p.N + 1) ^ 2 + 2 + 1 : ℕ) : ℝ) + 1 ≤ _
      rw [hN]; norm_num)⟩
  · have : √(2 * (3 * (d : ℝ) + 2 * h) * (3 * q' + 2 * h)) ≤ 2 ^ 99 := root_le (by positivity) (by
      calc _ ≤ 2 * (3 * 2 ^ 96 + 2 * 2 ^ 96) * (3 * 2 ^ 96 + 2 * 2 ^ 96 : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    unfold collisionBound; rw [hb, e]; push_cast
    calc _ ≤ (2 * 2 ^ 99 + 2 * 5832 * 2 ^ 64) ^ 2 * ((3 * 2 ^ 96 + 2 * 2 ^ 96 + 2 * 5832 * 2 ^ 64) * (1 / 2 ^ 256 : ℝ) ^ 2) := by gcongr
      _ ≤ _ := by norm_num
  · have : √((d : ℝ) * q' / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_le (by positivity) (by
      calc _ ≤ 2 ^ 96 * 2 ^ 96 / (2 ^ 256 : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    unfold x; linarith
  · have e₁ : (min (17 + 8) 25).choose (8 + 2) = 3268760 := by decide +kernel
    have e₂ : (min (17 + 8) 25).choose (8 + 1) = 2042975 := by decide +kernel
    have hr : (p.rows : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hr
    rw [Late.share, hN, hT, hf, e₁, e₂]
    calc _ ≤ ((3268760 : ℕ) * 2 ^ 21 + (2042975 : ℕ) * 16 ^ 6) / (q : ℝ) ^ 16 := by gcongr
      _ ≤ _ := by norm_num [q]
  · have : chained p π ≤ 2 ^ 33 := by
      simp only [chained, Late.perMove, hb, Fintype.card_prod, Fintype.card_fin, hN]; norm_num
    have : (chained p π : ℝ) ≤ 2 ^ 33 := by exact_mod_cast this
    calc _ ≤ (2 ^ 33 * 2 ^ 64 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · rw [parted, hb, hN]; push_cast; linarith
  · have : (Fintype.card Digest : ℝ) = 2 ^ 512 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
    show 1 / (Fintype.card Digest : ℝ) ≤ _
    rw [this, e]
end Gyre.Keyed.Typed.Lifted
