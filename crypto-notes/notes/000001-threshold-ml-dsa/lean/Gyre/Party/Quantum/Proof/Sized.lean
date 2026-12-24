import Gyre.Party.Quantum.Statement.Claim
import Gyre.Keyed.Quantum.Proof.Sizes
/-! # The total at 17 of 25 -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Engine Classical Gyre.Party.Bridge Quantum
open Gyre.Keyed.Typed.Lifted (busy chained parted sizes rooted root_le)

theorem chain_le (z : HashChain.Sizes) {ε c δ n m : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ (1 / 2 ^ 161) ^ 2) (c₀ : 0 ≤ c) (c₁ : c ≤ 2 ^ 97) (δ₀ : 0 ≤ δ)
    (δ₁ : δ ≤ 2 ^ 97) (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 98) (m₀ : 0 ≤ m) (m₁ : m ≤ 2 ^ 98) (γ₀ : 0 ≤ z.γ) (γ₁ : z.γ ≤ (1 / 2 ^ 256) ^ 2)
    (ν₁ : ((z.R : ℝ) + z.l) * z.ν + 2 ≤ (2 ^ 10) ^ 2) (ν₂ : (z.ν : ℝ) + 1 ≤ (2 ^ 5) ^ 2) : chainBound z ε c δ n m ≤ 1 / 2 ^ 120 := by
  have a₁ : √((c + n) * z.γ) ≤ 1 / 2 ^ 206 := root_le (by positivity) ((mul_le_mul (add_le_add c₁ n₁) γ₁ γ₀ (by positivity)).trans (by norm_num))
  have a₂ : √(δ * c) ≤ 2 ^ 97 := root_le (by positivity) (by rw [sq]; gcongr)
  have a₃ := root_le (by positivity) h₁
  have a₄ := root_le (by positivity) ν₁
  have a₅ := root_le (by positivity) ν₂
  have b₁ : m * ε ≤ (1 / 2 ^ 112) ^ 2 := (mul_le_mul m₁ h₁ h₀ (by positivity)).trans (by norm_num)
  have a₆ := root_le (by positivity) b₁
  unfold chainBound
  dsimp only
  set A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * √((c + n) * z.γ)) + n * √(z.ν + 1) * √((c + n) * z.γ)
  have hA : A ≤ 1 / 2 ^ 62 := by
    calc A ≤ 2 * 2 ^ 97 * (1 / 2 ^ 161 + 2 ^ 10 * (1 / 2 ^ 206)) + 2 ^ 98 * 2 ^ 5 * (1 / 2 ^ 206) := by unfold A; gcongr
      _ ≤ _ := by norm_num
  have A₀ : 0 ≤ A := by positivity
  have a₇ : √(m * ε + 2 * A * √(m * ε)) ≤ 1 / 2 ^ 62 := root_le (by positivity) (by
    calc _ ≤ (1 / 2 ^ 112) ^ 2 + 2 * (1 / 2 ^ 62) * (1 / 2 ^ 112 : ℝ) := by gcongr
      _ ≤ _ := by norm_num)
  calc _ ≤ (1 / 2 ^ 62 + 1 / 2 ^ 62 : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by norm_num
theorem total {win P b r e y : ℝ} (hb : 0 ≤ b) (hr : r ≤ 2 * b + 1 / 2 ^ 60) (he : e ≤ 1 / 2 ^ 100) (y₀ : 0 ≤ y) (hy : y ≤ 1 / 2 ^ 31 + 1 / 2 ^ 60)
    (h : Near win (P + r) y e) : win ≤ 2 * max P 0 + 4 * b + 1 / 2 ^ 58 := by
  have m := le_max_left P 0; have m₀ := le_max_right P 0
  have s : P + r + e ≤ max P 0 + 2 * b + 1 / 2 ^ 60 + 1 / 2 ^ 100 := by linarith
  have z : 0 ≤ max P 0 + 2 * b + 1 / 2 ^ 60 + 1 / 2 ^ 100 := by positivity
  have h' : √win ≤ √(max P 0 + 2 * b + 1 / 2 ^ 60 + 1 / 2 ^ 100) + y := h.trans (add_le_add_left (Real.sqrt_le_sqrt s) _)
  have q : win ≤ (√(max P 0 + 2 * b + 1 / 2 ^ 60 + 1 / 2 ^ 100) + y) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h'
  have y₂ : y ^ 2 ≤ (1 / 2 ^ 31 + 1 / 2 ^ 60) ^ 2 := pow_le_pow_left₀ y₀ hy 2
  nlinarith [Real.sq_sqrt z, sq_nonneg (√(max P 0 + 2 * b + 1 / 2 ^ 60 + 1 / 2 ^ 100) - y)]
theorem masses_pos (p : Setup) (a : ℕ) (i) : 0 ≤ Drawn.masses p a i := by fin_cases i <;> simp only [Drawn.masses] <;> simp <;> positivity
theorem linked_pos (p κ q d h a F G) : 0 ≤ linked p κ q d h a F G := by unfold linked chainBound; positivity
theorem collided_le {p : Setup} {q' d h a F G : ℕ} (hN : p.N = 25) (hq : (q' : ℝ) ≤ 2 ^ 96) (hd : (d : ℝ) ≤ 2 ^ 96) (hh : (h : ℝ) ≤ 2 ^ 96)
    (mv : (movesOf p a G : ℝ) ≤ 2 ^ 64) (ow : (own p a F : ℝ) ≤ 2 ^ 95) : collided p q' d h a F G ≤ 1 / 2 ^ 200 := by
  have bz : busy p = 5832 := by rw [busy, hN]; rfl
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  have c₁ : collided p q' d h a F G ≤ 1 / 2 ^ 200 := (min_le_left _ _).trans (by
    have : √(2 * (3 * (d : ℝ) + 2 * h) * (3 * q' + 2 * h)) ≤ 2 ^ 99 := root_le (by positivity) (by
      calc _ ≤ 2 * (3 * 2 ^ 96 + 2 * 2 ^ 96) * (3 * 2 ^ 96 + 2 * 2 ^ 96 : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    unfold collisionBound; rw [bz, e]; push_cast
    calc _ ≤ (2 * 2 ^ 99 + (2 * 5832 * 2 ^ 64 + 2 * 2 ^ 95)) ^ 2 * ((3 * 2 ^ 96 + 2 * 2 ^ 96 + (2 * 5832 * 2 ^ 64 + 2 * 2 ^ 95)) * (1 / 2 ^ 256 : ℝ) ^ 2) := by gcongr
      _ ≤ _ := by norm_num)
  exact c₁
theorem seeds_le {p : Setup} {q' d h a : ℕ} (hN : p.N = 25) (hq : (q' : ℝ) ≤ 2 ^ 96) (hd : (d : ℝ) ≤ 2 ^ 96) (hh : (h : ℝ) ≤ 2 ^ 96) (ha : (a : ℝ) ≤ 2 ^ 55) :
    let μ := Drawn.masses p a
    2 * √(d * q' * μ 0) + 2 * √(d * q' * μ 1) + 2 * √(d * q' * μ 2) ≤ 1 / 2 ^ 31 + 1 / 2 ^ 60 ∧ h * μ 0 + h * μ 1 + h * μ 2 + Drawn.guessed p 0 a ≤ 1 / 2 ^ 150 := by
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  have e' (x : ℝ) : x / 2 ^ 512 = x * (1 / 2 ^ 256) ^ 2 := by rw [div_eq_mul_one_div, e]
  have μ₀ : Drawn.masses p a 0 ≤ (1 / 2 ^ 220) ^ 2 := by
    show (p.N : ℝ) / 2 ^ 512 ≤ _; rw [e', hN]; norm_num
  have μ₁ : Drawn.masses p a 1 ≤ (1 / 2 ^ 220) ^ 2 := by
    show 2 * (a : ℝ) / 2 ^ 512 ≤ _; rw [e']
    calc _ ≤ 2 * 2 ^ 55 * (1 / 2 ^ 256 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have μ₂ : Drawn.masses p a 2 ≤ (1 / 2 ^ 220) ^ 2 + 1 / 2 ^ 256 := add_le_add μ₁ le_rfl
  have z := masses_pos p a
  have r (i) {u : ℝ} (hu : 0 ≤ u) (k : Drawn.masses p a i ≤ u ^ 2) : √((d : ℝ) * q' * Drawn.masses p a i) ≤ 2 ^ 96 * u := root_le (mul_nonneg (pow_nonneg zero_le_two _) hu) (by
    rw [mul_pow, sq (2 ^ 96 : ℝ)]
    exact mul_le_mul (mul_le_mul hd hq (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) k (z i) (mul_self_nonneg _))
  have r₀ := r 0 (by positivity) μ₀; have r₁ := r 1 (by positivity) μ₁
  have r₂ := r 2 (u := 1 / 2 ^ 128 + 1 / 2 ^ 220) (by positivity) (μ₂.trans (by norm_num))
  have s (i) {u : ℝ} (k : Drawn.masses p a i ≤ u) : (h : ℝ) * Drawn.masses p a i ≤ 2 ^ 96 * u := mul_le_mul hh k (z i) (by positivity)
  have s₀ := s 0 μ₀; have s₁ := s 1 μ₁; have s₂ := s 2 μ₂
  have gs : Drawn.guessed p 0 a ≤ 1 / 2 ^ 200 := by
    unfold Drawn.guessed; rw [e', hN]; push_cast
    calc _ ≤ (0 + 25 ^ 2) / 2 ^ 256 + (0 + 25 ^ 2 + 5 * (2 ^ 55) ^ 2) * (1 / 2 ^ 256 : ℝ) ^ 2 := by simp only [mul_zero]; gcongr
      _ ≤ _ := by norm_num
  exact ⟨by linarith, by linarith⟩
theorem sized : Sized := by
  intro p κ H E win wide Ends 𝒜 NG N L a F G q' d h hN hT hf hr hp hq hd hh ha hG hF 𝒯 P b
  have mv : movesOf p a G ≤ 2 ^ 64 := by unfold movesOf; rw [hN]; omega
  have ow : own p a F ≤ 2 ^ 95 := by unfold own callsOf; rw [hN]; omega
  refine ⟨mv, ow, fun hb under => ?_⟩
  have mv : (movesOf p a G : ℝ) ≤ 2 ^ 64 := by exact_mod_cast mv
  have ow : (own p a F : ℝ) ≤ 2 ^ 95 := by exact_mod_cast ow
  have hp : (p.procs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hp
  have hq : (q' : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have ha : (a : ℝ) ≤ 2 ^ 55 := by exact_mod_cast ha
  have bz : busy p = 5832 := by rw [busy, hN]; rfl
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  have e' (x : ℝ) : x / 2 ^ 512 = x * (1 / 2 ^ 256) ^ 2 := by rw [div_eq_mul_one_div, e]
  have x₁ : √((d : ℝ) * q' / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_le (by positivity) (by
    calc _ ≤ 2 ^ 96 * 2 ^ 96 / (2 ^ 256 : ℝ) := by gcongr
      _ ≤ _ := by norm_num)
  have c₃ : linked p κ q' d h a F G ≤ 1 / 2 ^ 120 := by
    refine (min_le_left _ _).trans <| chain_le _ (by unfold Late.share; positivity) ?_ (by positivity) (by linarith) (by positivity) (by linarith)
      (by positivity) ?_ (by positivity) ?_ (one_div_nonneg.2 (Nat.cast_nonneg _)) ?_ (by
        show ((1 : ℕ) + (3 * (10 + 30) + (p.f + 2) ^ 2 * (3 + 1) : ℕ) : ℝ) * ((p.N + 1) ^ 2 + 2 + 1 : ℕ) + 2 ≤ _
        rw [hN, hf]; norm_num) (by
        show (((p.N + 1) ^ 2 + 2 + 1 : ℕ) : ℝ) + 1 ≤ _
        rw [hN]; norm_num)
    · have e₁ : (min (17 + 8) 25).choose (8 + 2) = 3268760 := by decide +kernel
      have e₂ : (min (17 + 8) 25).choose (8 + 1) = 2042975 := by decide +kernel
      have hr : (p.rows : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hr
      rw [Late.share, hN, hT, hf, e₁, e₂]
      calc _ ≤ ((3268760 : ℕ) * 2 ^ 21 + (2042975 : ℕ) * 16 ^ 6) / (q : ℝ) ^ 16 := by gcongr
        _ ≤ _ := by norm_num [q]
    · have : chained p (prims κ) ≤ 2 ^ 33 := by
        simp only [chained, Late.perMove, bz, Fintype.card_prod, Fintype.card_fin, hN]; norm_num
      have : (chained p (prims κ) : ℝ) ≤ 2 ^ 33 := by exact_mod_cast this
      calc _ ≤ (2 ^ 33 * 2 ^ 64 + 2 ^ 95 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
    · rw [parted, bz, hN]; push_cast; linarith
    · have : (Fintype.card Gyre.Keyed.Digest : ℝ) = 2 ^ 512 := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
      show 1 / (Fintype.card Gyre.Keyed.Digest : ℝ) ≤ _
      rw [this, e]
  have c₁ := collided_le hN hq hd hh mv ow
  obtain ⟨y₁, y₂⟩ := seeds_le hN hq hd hh ha
  refine total hb ?_ (by linarith) (by positivity) y₁ under
  have c₀ := linked_pos p κ q' d h a F G
  have t₁ : 2 * (p.N : ℝ) * movesOf p a G / 2 ^ 256 ≤ 1 / 2 ^ 120 := by
    rw [hN]; calc _ ≤ 2 * ((25 : ℕ) : ℝ) * 2 ^ 64 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  have t₂ : ((own p a F : ℝ) + h) / 2 ^ 256 ≤ 1 / 2 ^ 120 := (div_le_div_of_nonneg_right (add_le_add ow hh) (by positivity)).trans (by norm_num)
  have t₃ : (p.procs : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 120 := by
    rw [e']; calc _ ≤ (2 ^ 64 : ℝ) ^ 2 * (1 / 2 ^ 256) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have y₀ : 0 ≤ b + linked p κ q' d h a F G + 2 * p.N * movesOf p a G / 2 ^ 256 + (own p a F + h) / 2 ^ 256 := by positivity
  have x₂ : (2 * √((d : ℝ) * q' / 2 ^ 256)) ^ 2 ≤ (1 / 2 ^ 31) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold rooted
  nlinarith [Real.sq_sqrt y₀, sq_nonneg (√(b + linked p κ q' d h a F G + 2 * p.N * movesOf p a G / 2 ^ 256 + (own p a F + h) / 2 ^ 256) -
    2 * √((d : ℝ) * q' / 2 ^ 256))]
end Gyre.Party.Lifted
