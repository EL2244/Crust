import Gyre.Party.Many.Quantum.Statement.Prices
import Gyre.Party.Many.Proof.Early
import Gyre.Records.Quantum.Proof.Sizes
/-! # The terms in numbers -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Quantum
open Gyre.Engine (Setup)
open Gyre.Records.Late (share perMove)
open Gyre.Records.Typed.Lifted (busy chained parted spent sizes rooted cross chain_ge share_nonneg)
open Gyre.Keyed.Typed.Lifted (root_le)

theorem chain_le (z : HashChain.Sizes) {ε c δ n m u v : ℝ} (h₀ : 0 ≤ ε) (u₀ : 0 ≤ u) (u₁ : u ≤ 1 / 2 ^ 109) (h₁ : ε ≤ u ^ 2) (hv : 33 / 16 * (u + 1 / 2 ^ 172) ≤ v)
    (c₀ : 0 ≤ c) (c₁ : c ≤ 2 ^ 128) (δ₀ : 0 ≤ δ) (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 104) (m₀ : 0 ≤ m) (m₁ : m ≤ 2 ^ 102) (γ₀ : 0 ≤ z.γ) (γ₁ : z.γ ≤ (1 / 2 ^ 256) ^ 2)
    (ν₁ : ((z.R : ℝ) + z.l) * z.ν + 2 ≤ (2 ^ 19) ^ 2) (ν₂ : (z.ν : ℝ) + 1 ≤ (2 ^ 11) ^ 2) :
    chainBound z ε c δ n m ≤ 3 / 2 * v ^ 2 * (δ * c) + 1 / 2 ^ 104 := by
  have a₁ : √((c + n) * z.γ) ≤ 1 / 2 ^ 191 := root_le (by positivity) ((mul_le_mul (add_le_add c₁ n₁) γ₁ γ₀ (by positivity)).trans (by norm_num))
  have a₃ := root_le u₀ h₁
  have a₄ := root_le (by positivity) ν₁
  have a₅ := root_le (by positivity) ν₂
  have b₁ : m * ε ≤ (1 / 2 ^ 58) ^ 2 := (mul_le_mul m₁ (h₁.trans (pow_le_pow_left₀ u₀ u₁ 2)) h₀ (by positivity)).trans (by norm_num)
  have a₆ := root_le (by positivity) b₁
  have r₀ := Real.sqrt_nonneg (δ * c)
  have r₁ := Real.sq_sqrt (mul_nonneg δ₀ c₀)
  unfold chainBound
  dsimp only
  set A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * √((c + n) * z.γ)) + n * √(z.ν + 1) * √((c + n) * z.γ)
  have hA : A ≤ 2 * √(δ * c) * (u + 2 ^ 19 * (1 / 2 ^ 191)) + 2 ^ 104 * 2 ^ 11 * (1 / 2 ^ 191) := by unfold A; gcongr
  have A₀ : 0 ≤ A := by positivity
  have a₇ : √(m * ε + 2 * A * √(m * ε)) ≤ A / 32 + 32 * (1 / 2 ^ 58) := root_le (by positivity) (by
    have := mul_le_mul_of_nonneg_left a₆ A₀
    nlinarith [sq_nonneg A])
  generalize √(δ * c) = r at *
  have s : A + √(m * ε + 2 * A * √(m * ε)) ≤ v * r + 9 / 8 / 2 ^ 53 := by nlinarith [mul_le_mul_of_nonneg_right hv r₀]
  refine (pow_le_pow_left₀ (by positivity) s 2).trans ?_
  rw [← r₁]
  nlinarith [sq_nonneg (v * r - 2 * (9 / 8 / 2 ^ 53))]
theorem share_le {p : Setup} {T c : ℕ} (hT : p.T ≤ T) (hc : T.choose (T / 2) = c) (hr : p.rows ≤ 2 ^ 24) : share p ≤ (c * 2 ^ 24 + c * 16 ^ 6) / (q : ℝ) ^ 16 := by
  have one (k) : p.T.choose k ≤ c := hc ▸ (Nat.choose_le_choose k hT).trans (Nat.choose_le_middle k T)
  have hr : (p.rows : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hr
  unfold share; gcongr <;> exact one _
theorem choose_half : Nat.choose 128 (128 / 2) = 23951146041928082866135587776380551750 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem digests (p : Setup) (π) : (sizes p π).γ = (1 / 2 ^ 256) ^ 2 := by
  have : (Fintype.card Gyre.Keyed.Digest : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  show 1 / (Fintype.card Gyre.Keyed.Digest : ℝ) = _
  rw [this, div_pow, one_pow, ← pow_mul]
set_option exponentiation.threshold 600 in
theorem void_any (p : Setup) (a F G : ℕ) : 1 ≤ collided p 0 0 (2 ^ 170) a F G := by
  unfold collided collisionBound
  dsimp only
  generalize hc : (2 * (busy p : ℝ) * movesOf a G + 2 * own p a F) = c
  have c₀ : 0 ≤ c := hc ▸ by positivity
  rw [show ((2 ^ 170 : ℕ) : ℝ) = 2 ^ 170 by norm_num]
  generalize hh : (2 : ℝ) ^ 170 = u
  have e : (1 : ℝ) ≤ (2 * u) ^ 2 * ((2 * u) * (1 / 2 ^ 512)) := by rw [← hh]; norm_num
  have u₀ : 0 ≤ u := hh ▸ by positivity
  have s : 2 * u ≤ √(2 * (2 * u) * (2 * u)) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u])
  have z := Real.sqrt_nonneg 0
  simp only [Nat.cast_zero, mul_zero, zero_add]
  refine le_min (e.trans ?_) (e.trans ?_) <;> gcongr <;> linarith
theorem large : Large := by
  refine fun p κ K a F G q' d h => ⟨fun hT hf => ?_, void_any p a F G⟩
  have z := share_nonneg p
  have s : 1 / 2 ^ 220 ≤ share p := by
    rw [share, hT, show min (p.f + 1) (128 / 2) = 128 / 2 by omega, choose_half]
    exact le_trans (by norm_num [q]) (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  have four {x : ℝ} (hx : 0 ≤ x) : x / 2 ^ 218 ≤ 4 * x * share p := by linarith [mul_le_mul_of_nonneg_left s hx]
  refine ⟨(four (by positivity)).trans (le_min (chain_ge _ z (by positivity) (by gcongr <;> exact le_add_of_nonneg_right (by positivity)) (by positivity))
    (chain_ge _ z (by positivity) le_rfl (by positivity))), le_min (le_trans (by norm_num) ((four (x := 2 ^ 218) (by positivity)).trans
      (chain_ge _ z (by positivity) (by norm_num) (by positivity)))) ?_⟩
  unfold chainBound
  dsimp only
  generalize hn : (chained p (primitives p κ K) : ℝ) * movesOf a G + own p a F + ((2 ^ 164 : ℕ) : ℝ) = n
  have n₀ : (2 ^ 164 : ℝ) ≤ n := hn ▸ le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have a₁ : (2 ^ 10 : ℝ) ≤ √((sizes p (primitives p κ K)).ν + 1) := Real.le_sqrt_of_sq_le (by
    have : 2 ^ 20 ≤ 2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 + 1 := by rw [hT]; omega
    show _ ≤ ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1
    exact_mod_cast this)
  have a₂ : (1 / 2 ^ 174 : ℝ) ≤ √((((0 : ℕ) : ℝ) + n) * (sizes p (primitives p κ K)).γ) := Real.le_sqrt_of_sq_le (by
    rw [digests, Nat.cast_zero, zero_add]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right n₀ (by positivity)))
  have n₁ : 0 ≤ n := le_trans (by positivity) n₀
  refine one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity))
  calc (1 : ℝ) = 2 ^ 164 * 2 ^ 10 * (1 / 2 ^ 174) := by norm_num
    _ ≤ _ := by gcongr
/-- Two roots opened at a factor 2 each. -/
theorem opened {win P b c t u e x y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : 0 ≤ u) (he : 0 ≤ e) (y₀ : 0 ≤ y)
    (h : Near win (P + (t + (√(b + c + u) + x) ^ 2)) y e) : win ≤ 2 * max P 0 + 2 * e + 4 * b + 4 * c + 2 * t + 4 * u + 4 * x ^ 2 + 2 * y ^ 2 := by
  have m := le_max_left P 0; have m₀ := le_max_right P 0
  have w : 0 ≤ b + c + u := by positivity
  have s : P + (t + (√(b + c + u) + x) ^ 2) + e ≤ max P 0 + t + 2 * (b + c + u) + 2 * x ^ 2 + e := by nlinarith [Real.sq_sqrt w, sq_nonneg (√(b + c + u) - x)]
  have z : 0 ≤ max P 0 + t + 2 * (b + c + u) + 2 * x ^ 2 + e := by positivity
  have q : win ≤ (√(max P 0 + t + 2 * (b + c + u) + 2 * x ^ 2 + e) + y) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).1 (h.trans (add_le_add_left (Real.sqrt_le_sqrt s) _))
  nlinarith [Real.sq_sqrt z, sq_nonneg (√(max P 0 + t + 2 * (b + c + u) + 2 * x ^ 2 + e) - y)]
variable {p : Setup} {κ : Fixed} {K a F G q' d h : ℕ}
theorem busy_le (hN : p.N ≤ 2 ^ 10) : busy p ≤ 16842816 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show p.N + 2 ≤ 1026 by omega) 2)
theorem countSizes : CountSizes := by
  intro p κ K q' d h a F G ⟨hN, hT, _, _, _, _, _, _, _, _, hh, ha, hG, hF⟩ a' h'
  have mv : a' ≤ 300 * 2 ^ 56 := by unfold a' movesOf; omega
  have ow : h' ≤ (2 ^ 23 + 2 ^ 15) * (2 ^ 77 + 2 ^ 55) + 2 ^ 96 := by
    have := Nat.mul_le_mul (show 2 ^ 23 + 32 * p.N ≤ 2 ^ 23 + 2 ^ 15 by omega) (Nat.add_le_add hF ha)
    unfold h' own callsOf; omega
  have bz := busy_le hN
  have h₁ := Nat.mul_le_mul (show spent p ≤ 2 ^ 37 + 2 ^ 30 by unfold spent; omega) (Nat.add_le_add_right mv 2)
  have h₂ := Nat.mul_le_mul bz (Nat.add_le_add_right mv 2)
  have h₃ := Nat.mul_le_mul_right a' (Nat.add_le_add_right hT 1)
  exact ⟨by omega, by omega, by omega, by omega, by omega, fun u => by have : a' ≤ 300 * 2 ^ 48 := (by unfold a' movesOf; omega); omega⟩
theorem collided_le (hN : p.N ≤ 2 ^ 10) (hq : (q' : ℝ) ≤ 2 ^ 128) (hd : (d : ℝ) ≤ 2 ^ 128) (hh : (h : ℝ) ≤ 2 ^ 96)
    (mv : (movesOf a G : ℝ) ≤ 2 ^ 65) (ow : (own p a F : ℝ) ≤ 2 ^ 101) : collided p q' d h a F G ≤ 1 / 2 ^ 116 := by
  have hb : (busy p : ℝ) ≤ 2 ^ 25 := by exact_mod_cast (busy_le hN).trans (by norm_num)
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  have : √(2 * (3 * (d : ℝ) + 2 * h) * (3 * q' + 2 * h)) ≤ 2 ^ 131 := root_le (by positivity) (by
    calc _ ≤ 2 * (3 * 2 ^ 128 + 2 * 2 ^ 96) * (3 * 2 ^ 128 + 2 * 2 ^ 96 : ℝ) := by gcongr
      _ ≤ _ := by norm_num)
  refine (min_le_left _ _).trans ?_
  unfold collisionBound; rw [e]
  calc _ ≤ (2 * 2 ^ 131 + (2 * 2 ^ 25 * 2 ^ 65 + 2 * 2 ^ 101)) ^ 2 * ((3 * 2 ^ 128 + 2 * 2 ^ 96 + (2 * 2 ^ 25 * 2 ^ 65 + 2 * 2 ^ 101)) * (1 / 2 ^ 256 : ℝ) ^ 2) := by
        gcongr
    _ ≤ _ := by norm_num
theorem chains_le {u v : ℝ} (hN : p.N ≤ 2 ^ 10) (hT : p.T ≤ 128) (hf : p.f ≤ 63) (hq : (q' : ℝ) ≤ 2 ^ 128) (mv : (movesOf a G : ℝ) ≤ 2 ^ 65)
    (ow : (own p a F : ℝ) + h ≤ 2 ^ 101) (u₀ : 0 ≤ u) (u₁ : u ≤ 1 / 2 ^ 109) (hu : share p ≤ u ^ 2) (hv : 33 / 16 * (u + 1 / 2 ^ 172) ≤ v) :
    chains p κ K q' d h a F G ≤ 3 / 2 * v ^ 2 * (d * q') + 1 / 2 ^ 104 := by
  have hb := busy_le hN
  have ν : 2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 ≤ 2 * 64 * 129 ^ 2 + 5 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hf 1)) (Nat.pow_le_pow_left (Nat.add_le_add_right hT 1) 2); omega
  refine (min_le_right _ _).trans <| chain_le _ (share_nonneg p) u₀ u₁ hu hv (by positivity) hq (by positivity) (by positivity) ?_ (by positivity) ?_
    (one_div_nonneg.2 (Nat.cast_nonneg _)) (digests ..).le ?_ ?_
  · have : chained p (primitives p κ K) ≤ 2 ^ 38 := by
      simp only [chained, perMove, Fintype.card_prod, Fintype.card_fin]; omega
    have : (chained p (primitives p κ K) : ℝ) ≤ 2 ^ 38 := by exact_mod_cast this
    linarith [mul_le_mul this mv (Nat.cast_nonneg _) (by positivity)]
  · have : (parted p : ℝ) ≤ 2 ^ 26 := by exact_mod_cast (show parted p ≤ 2 ^ 26 by unfold parted; omega)
    linarith [mul_le_mul this mv (Nat.cast_nonneg _) (by positivity)]
  · have := Nat.mul_le_mul (show 1 + (7 * (10 + 30) + (p.f + 2) ^ 2 * (7 + 1)) ≤ 281 + 65 ^ 2 * 8 by
      have := Nat.pow_le_pow_left (Nat.add_le_add_right hf 2) 2; omega) ν
    show ((1 : ℕ) + (7 * (10 + 30) + (p.f + 2) ^ 2 * (7 + 1) : ℕ) : ℝ) * (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) + 2 ≤ _
    exact_mod_cast (Nat.add_le_add_right this 2).trans (by norm_num)
  · show ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1 ≤ _
    exact_mod_cast (Nat.add_le_add_right ν 1).trans (by norm_num)
theorem seeds_le (hN : (p.N : ℝ) ≤ 2 ^ 10) (hK : (K : ℝ) ≤ 2 ^ 30) (hh : (h : ℝ) ≤ 2 ^ 96) (ha : (a : ℝ) ≤ 2 ^ 55) : let μ := Drawn.masses K a
    (2 * √(d * q' * μ 0) + 2 * √(d * q' * μ 1) + 2 * √(d * q' * μ 2)) ^ 2 ≤ 9 / 4 * (d * q' / 2 ^ 248) ∧ (∀ i, 0 ≤ h * μ i ∧ h * μ i ≤ 1 / 2 ^ 152) ∧
      0 ≤ Drawn.guessed p K 0 a ∧ Drawn.guessed p K 0 a ≤ 1 / 2 ^ 200 := by
  intro μ
  have e' (x : ℝ) : x / 2 ^ 512 = x * (1 / 2 ^ 256) ^ 2 := by rw [div_eq_mul_one_div, div_pow, one_pow, ← pow_mul]
  have μ₀ : μ 0 ≤ (1 / 2 ^ 228) ^ 2 := by
    show (K : ℝ) / 2 ^ 512 ≤ _; rw [e']
    exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans (by norm_num)
  have μ₁ : μ 1 ≤ (1 / 2 ^ 228) ^ 2 := by
    show 2 * (a : ℝ) / 2 ^ 512 ≤ _; rw [e']
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha two_pos.le) (by positivity)).trans (by norm_num)
  have μ₂ : μ 2 ≤ (23 / 32 / 2 ^ 124) ^ 2 := (add_le_add μ₁ le_rfl).trans (by norm_num)
  have m (i) : 0 ≤ μ i ∧ μ i ≤ 1 / 2 ^ 248 := by
    fin_cases i
    exacts [⟨show 0 ≤ (K : ℝ) / 2 ^ 512 by positivity, μ₀.trans (by norm_num)⟩, ⟨show 0 ≤ 2 * (a : ℝ) / 2 ^ 512 by positivity, μ₁.trans (by norm_num)⟩,
      ⟨show 0 ≤ 2 * (a : ℝ) / 2 ^ 512 + 128 / 2 ^ 256 by positivity, μ₂.trans (by norm_num)⟩]
  have z : (0 : ℝ) ≤ d * q' := by positivity
  have r {x u : ℝ} (hu : 0 ≤ u) (k : x ≤ u ^ 2) : √((d : ℝ) * q' * x) ≤ √(d * q') * u := root_le (mul_nonneg (Real.sqrt_nonneg _) hu) (by
    rw [mul_pow, Real.sq_sqrt z]; exact mul_le_mul_of_nonneg_left k z)
  refine ⟨(pow_le_pow_left₀ (by positivity) (show _ ≤ 3 / 2 / 2 ^ 124 * √(d * q') by
      linarith [r (by positivity) μ₀, r (by positivity) μ₁, r (by positivity) μ₂, Real.sqrt_nonneg ((d : ℝ) * q')]) 2).trans ?_,
    fun i => ⟨mul_nonneg (Nat.cast_nonneg _) (m i).1, (mul_le_mul hh (m i).2 (m i).1 (by positivity)).trans (by norm_num)⟩,
    by unfold Drawn.guessed; positivity, ?_⟩
  · rw [mul_pow, Real.sq_sqrt z]; linarith
  · unfold Drawn.guessed; rw [e']; push_cast
    calc _ ≤ (0 + (2 ^ 10) ^ 2) / 2 ^ 256 + (0 + (2 ^ 10 + 2 ^ 30) ^ 2 + 5 * (2 ^ 55) ^ 2) * (1 / 2 ^ 256 : ℝ) ^ 2 := by simp only [mul_zero]; gcongr
      _ ≤ _ := by norm_num
theorem clash_le : (primitives p κ K).clash ≤ kemSpread κ := by
  rw [Records.Primitives.clash, Keyed.pr_closed]
  simp only [primitives, Bridge.prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, Common.mean_bind, Common.mean_map, Common.mean_pure]
  exact ENNReal.toReal_le_of_le_ofReal (kemSpread_nonneg κ) (Common.mean_le _ fun _ _ => (Common.mean_mono _ fun _ _ => ind_mono Eq.symm).trans (key_le _))
/-- The total, for any values of the terms of hard problems. -/
theorem sized_of {win P b : ℝ} (co : Corner p κ K q' d h a F G) (hb : 0 ≤ b) (μ : Fin 3 → ℝ) (hμ : μ = Drawn.masses K a)
    (under : Near win (P + rooted p (primitives p κ K) (movesOf a G) (collided p q' d h a F G) (2 * √(d * q' / 2 ^ 256)) ((own p a F + h) / 2 ^ 256)
      (chains p κ K q' d h a F G) b) (2 * √(d * q' * μ 0) + 2 * √(d * q' * μ 1) + 2 * √(d * q' * μ 2))
      (collided p q' d h a F G + alike p κ + ahead p κ K a + h * μ 0 + h * μ 1 + h * μ 2 + Drawn.guessed p K 0 a)) :
    win ≤ 2 * max P 0 + 2 * alike p κ + 4 * b + hashed p q' d := by
  subst hμ
  obtain ⟨mv, ow, -⟩ := countSizes _ _ _ _ _ _ _ _ _ co
  obtain ⟨hN, hT, hf, hr, hp, hK, hs, hx, hq, hd, hh, ha, -⟩ := co
  have hk : (Records.Typed.Lifted.linked (primitives p κ K) : ℝ) ≤ 2 ^ 38 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hT) hK).trans (by norm_num)
  have bz : (busy p : ℝ) ≤ 2 ^ 25 := by exact_mod_cast (busy_le hN).trans (by norm_num)
  have hn : (p.N : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hN
  have ht : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
  have hK : (K : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hK
  have hK' : ((primitives p κ K).slots : ℝ) ≤ 2 ^ 30 := hK
  have mv : (movesOf a G : ℝ) ≤ 2 ^ 65 := by exact_mod_cast mv
  have ow : (own p a F : ℝ) + h ≤ 2 ^ 101 := by exact_mod_cast ow
  have hp : (p.procs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hp
  have hq : (q' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have ha : (a : ℝ) ≤ 2 ^ 55 := by exact_mod_cast ha
  have z : (0 : ℝ) ≤ d * q' := by positivity
  have x₂ : (2 * √((d : ℝ) * q' / 2 ^ 256)) ^ 2 = 4 * (d * q' / 2 ^ 256) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have t₀ : ahead p κ K a ≤ 1 / 2 ^ 120 := (mul_le_mul (show 2 * (p.T : ℝ) * a * K ≤ 2 * 128 * 2 ^ 55 * 2 ^ 30 by gcongr) hs (kemSpread_nonneg κ)
    (by norm_num)).trans (by norm_num)
  have t₁ : (3 * (p.N : ℝ) * movesOf a G + Records.Typed.Lifted.linked (primitives p κ K) * (primitives p κ K).slots) / 2 ^ 256 ≤ 1 / 2 ^ 120 := by
    calc _ ≤ (3 * 2 ^ 10 * 2 ^ 65 + 2 ^ 38 * 2 ^ 30 : ℝ) / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  have t₂ : ((own p a F : ℝ) + h) / 2 ^ 256 ≤ 1 / 2 ^ 120 := (div_le_div_of_nonneg_right ow (by positivity)).trans (by norm_num)
  have t₆ : (busy p : ℝ) * movesOf a G / 2 ^ 248 ≤ 1 / 2 ^ 120 := by
    calc _ ≤ (2 ^ 25 * 2 ^ 65 : ℝ) / 2 ^ 248 := by gcongr
      _ ≤ _ := by norm_num
  have t₃ : (p.procs : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 120 := by
    rw [div_eq_mul_one_div, show (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 by rw [div_pow, one_pow, ← pow_mul]]
    calc _ ≤ (2 ^ 64 : ℝ) ^ 2 * (1 / 2 ^ 256) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have k₀ : 0 ≤ (primitives p κ K).clash := ENNReal.toReal_nonneg
  have x₀ : 0 ≤ cross (primitives p κ K) := ENNReal.toReal_nonneg
  have s₀ : 0 ≤ alike p κ := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have t₄ : ((primitives p κ K).slots : ℝ) ^ 2 * (primitives p κ K).clash ≤ 1 / 2 ^ 120 :=
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hK' 2) (clash_le.trans hs) k₀ (by norm_num)).trans (by norm_num)
  have t₅ : (Records.Typed.Lifted.linked (primitives p κ K) : ℝ) ^ 2 * cross (primitives p κ K) ≤ 1 / 2 ^ 120 :=
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hx x₀ (by norm_num)).trans (by norm_num)
  have c₀ : 0 ≤ collided p q' d h a F G := by unfold collided collisionBound; positivity
  have c₁ := collided_le hN hq hd hh mv (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg h)) ow)
  have sd := seeds_le (K := K) (d := d) (q' := q') hn hK hh ha
  dsimp only at sd
  obtain ⟨y₁, y₂, g₀, g₁⟩ := sd
  rw [rooted, add_assoc (b + _)] at under
  have := opened hb (by unfold chains chainBound; positivity) (add_nonneg (add_nonneg (add_nonneg (add_nonneg c₀ (by positivity)) (mul_nonneg (sq_nonneg _) k₀))
    (mul_nonneg (sq_nonneg _) x₀)) (by positivity)) (by positivity) (by linarith [(y₂ 0).1, (y₂ 1).1, (y₂ 2).1, ahead_nonneg p κ K a]) (by positivity) under
  generalize (p.procs : ℝ) ^ 2 / 2 ^ 512 = w at t₃ this
  unfold hashed
  split_ifs with small
  · have c₃ := chains_le (κ := κ) (K := K) (d := d) (u := 1 / 2 ^ 160) (v := 1 / 2 ^ 158) hN hT hf hq mv ow (by positivity) (by norm_num)
      ((share_le small (c := 5200300) (by decide +kernel) hr).trans (by norm_num [q])) (by norm_num)
    linarith [(y₂ 0).2, (y₂ 1).2, (y₂ 2).2]
  · have c₃ := chains_le (κ := κ) (K := K) (d := d) (u := 19 / 25 / 2 ^ 109) (v := 159 / 100 / 2 ^ 109) hN hT hf hq mv ow (by positivity) (by norm_num)
      ((share_le hT choose_half hr).trans (by norm_num [q])) (by norm_num)
    linarith [(y₂ 0).2, (y₂ 1).2, (y₂ 2).2]
theorem sized : Sized := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ co hb under => sized_of co hb _ rfl under
end Gyre.Party.Many.Lifted
