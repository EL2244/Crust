import Gyre.Records.Quantum.Statement.Prices
import Gyre.Records.Quantum.Proof.Any
import Gyre.Keyed.Quantum.Proof.Sizes
/-! # The terms in numbers -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Classical Finset Quantum
open Gyre.Engine (Setup gyre)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Typed.Lifted (root_le)
open scoped BigOperators

theorem chain_le (z : HashChain.Sizes) {ε c δ n m : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ (3 / 2 ^ 162) ^ 2) (c₀ : 0 ≤ c) (c₁ : c ≤ 2 ^ 97) (δ₀ : 0 ≤ δ)
    (δ₁ : δ ≤ 2 ^ 97) (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 98) (m₀ : 0 ≤ m) (m₁ : m ≤ 2 ^ 86) (γ₀ : 0 ≤ z.γ) (γ₁ : z.γ ≤ (1 / 2 ^ 256) ^ 2)
    (ν₁ : ((z.R : ℝ) + z.l) * z.ν + 2 ≤ (2 ^ 12) ^ 2) (ν₂ : (z.ν : ℝ) + 1 ≤ (2 ^ 7) ^ 2) : chainBound z ε c δ n m ≤ 1 / 2 ^ 120 := by
  have a₁ : √((c + n) * z.γ) ≤ 1 / 2 ^ 206 := root_le (by positivity) ((mul_le_mul (add_le_add c₁ n₁) γ₁ γ₀ (by positivity)).trans (by norm_num))
  have a₂ : √(δ * c) ≤ 2 ^ 97 := root_le (by positivity) (by rw [sq]; gcongr)
  have a₃ := root_le (by positivity) h₁
  have a₄ := root_le (by positivity) ν₁
  have a₅ := root_le (by positivity) ν₂
  have b₁ : m * ε ≤ (1 / 2 ^ 117) ^ 2 := (mul_le_mul m₁ h₁ h₀ (by positivity)).trans (by norm_num)
  have a₆ := root_le (by positivity) b₁
  unfold chainBound
  dsimp only
  set A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * √((c + n) * z.γ)) + n * √(z.ν + 1) * √((c + n) * z.γ)
  have hA : A ≤ 1 / 2 ^ 62 := by
    calc A ≤ 2 * 2 ^ 97 * (3 / 2 ^ 162 + 2 ^ 12 * (1 / 2 ^ 206)) + 2 ^ 98 * 2 ^ 7 * (1 / 2 ^ 206) := by unfold A; gcongr
      _ ≤ _ := by norm_num
  have A₀ : 0 ≤ A := by positivity
  have a₇ : √(m * ε + 2 * A * √(m * ε)) ≤ 1 / 2 ^ 62 := root_le (by positivity) (by
    calc _ ≤ (1 / 2 ^ 117) ^ 2 + 2 * (1 / 2 ^ 62) * (1 / 2 ^ 117 : ℝ) := by gcongr
      _ ≤ _ := by norm_num)
  calc _ ≤ (1 / 2 ^ 62 + 1 / 2 ^ 62 : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by norm_num
theorem priced : Priced := by
  intro p π q' d h a ⟨hN, hT, hf, hr, hp, hs, hl, hc, hx, hq, hd, hh, ha⟩ e₁ x e₃
  have hb' : busy p ≤ 16842816 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show p.N + 2 ≤ 1026 by omega) 2)
  have hb : (busy p : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hb'.trans (by norm_num)
  have hk : (linked π : ℝ) ≤ 2 ^ 36 := by exact_mod_cast (show linked π ≤ 2 ^ 36 by rw [linked, hs]; omega)
  have hn : (p.N : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hN
  have hl : (π.slots : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hl
  have hp : (p.procs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hp
  have hq : (q' : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have ha : (a : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have e : (1 : ℝ) / 2 ^ 512 = (1 / 2 ^ 256) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
  suffices s : e₁ ≤ 1 / 2 ^ 205 ∧ x ≤ 1 / 2 ^ 31 ∧ e₃ ≤ 1 / 2 ^ 120 by
    refine ⟨s, fun b hb₀ => ?_⟩
    have x₀ : 0 ≤ x := by positivity
    have c₀ : 0 ≤ e₃ := by unfold e₃ chains chainBound; positivity
    have t₁ : (3 * (p.N : ℝ) * a + linked π * π.slots) / 2 ^ 256 ≤ 1 / 2 ^ 120 := by
      calc _ ≤ (3 * 2 ^ 10 * 2 ^ 60 + 2 ^ 36 * 2 ^ 30 : ℝ) / 2 ^ 256 := by gcongr
        _ ≤ _ := by norm_num
    have t₂ : (h : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 120 := (div_le_div_of_nonneg_right hh (by positivity)).trans (by norm_num)
    have t₃ : (p.procs : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 120 := by
      rw [div_eq_mul_one_div, e]; calc _ ≤ (2 ^ 64 : ℝ) ^ 2 * (1 / 2 ^ 256) ^ 2 := by gcongr
        _ ≤ _ := by norm_num
    have t₄ : (π.slots : ℝ) ^ 2 * π.clash ≤ 1 / 2 ^ 120 := by
      calc _ ≤ (2 ^ 30 : ℝ) ^ 2 * (1 / 2 ^ 250) := by have : 0 ≤ π.clash := Env.pr_nonneg _ _; gcongr
        _ ≤ _ := by norm_num
    have t₅ : (linked π : ℝ) ^ 2 * cross π ≤ 1 / 2 ^ 120 := by
      calc _ ≤ (2 ^ 36 : ℝ) ^ 2 * (1 / 2 ^ 250) := by have : 0 ≤ cross π := Env.pr_nonneg _ _; gcongr
        _ ≤ _ := by norm_num
    have t₆ : (busy p : ℝ) * a / 2 ^ 248 ≤ 1 / 2 ^ 120 := by
      calc _ ≤ (2 ^ 25 * 2 ^ 60 : ℝ) / 2 ^ 248 := by gcongr
        _ ≤ _ := by norm_num
    have x₂ : x ^ 2 ≤ (1 / 2 ^ 31) ^ 2 := pow_le_pow_left₀ x₀ s.2.1 2
    unfold rooted
    generalize hy : b + e₃ + _ + (h : ℝ) / 2 ^ 256 = y
    have y₀ : 0 ≤ y := by rw [← hy]; positivity
    have : (√y + x) ^ 2 ≤ 2 * y + 2 * x ^ 2 := by nlinarith [Real.sq_sqrt y₀, sq_nonneg (√y - x)]
    linarith [s.1, s.2.2]
  refine ⟨(min_le_left _ _).trans ?_, ?_, (min_le_left _ _).trans <| chain_le _ (share_nonneg p) ?_ (by positivity) (by linarith) (by positivity)
    (by linarith) (by positivity) ?_ (by positivity) ?_ (one_div_nonneg.2 (Nat.cast_nonneg _)) ?_ (by
      show ((1 : ℕ) + (7 * (10 + 30) + (p.f + 2) ^ 2 * (7 + 1) : ℕ) : ℝ) * (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) + 2 ≤ _
      rw [hT, hf]; norm_num) (by
      show ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1 ≤ _
      rw [hT, hf]; norm_num)⟩
  · have : √(2 * (3 * (d : ℝ) + 2 * h) * (3 * q' + 2 * h)) ≤ 2 ^ 99 := root_le (by positivity) (by
      calc _ ≤ 2 * (3 * 2 ^ 96 + 2 * 2 ^ 96) * (3 * 2 ^ 96 + 2 * 2 ^ 96 : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    unfold collisionBound; rw [e]
    calc _ ≤ (2 * 2 ^ 99 + 2 * 2 ^ 25 * 2 ^ 60) ^ 2 * ((3 * 2 ^ 96 + 2 * 2 ^ 96 + 2 * 2 ^ 25 * 2 ^ 60) * (1 / 2 ^ 256 : ℝ) ^ 2) := by gcongr
      _ ≤ _ := by norm_num
  · have : √((d : ℝ) * q' / 2 ^ 256) ≤ 1 / 2 ^ 32 := root_le (by positivity) (by
      calc _ ≤ 2 ^ 96 * 2 ^ 96 / (2 ^ 256 : ℝ) := by gcongr
        _ ≤ _ := by norm_num)
    unfold x; linarith
  · have e₁ : (25 : ℕ).choose (min (8 + 2) (25 / 2)) = 3268760 := by decide +kernel
    have e₂ : (25 : ℕ).choose (min (8 + 1) (25 / 2)) = 2042975 := by decide +kernel
    have hr : (p.rows : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hr
    rw [Late.share, hT, hf, e₁, e₂]
    calc _ ≤ ((3268760 : ℕ) * 2 ^ 24 + (2042975 : ℕ) * 16 ^ 6) / (q : ℝ) ^ 16 := by gcongr
      _ ≤ _ := by norm_num [q]
  · have : chained p π ≤ 2 ^ 38 := by
      simp only [chained, Late.perMove, Fintype.card_prod, Fintype.card_fin]; omega
    have : (chained p π : ℝ) ≤ 2 ^ 38 := by exact_mod_cast this
    calc _ ≤ (2 ^ 38 * 2 ^ 60 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have : (parted p : ℝ) ≤ 2 ^ 26 := by exact_mod_cast (show parted p ≤ 2 ^ 26 by unfold parted; omega)
    calc _ ≤ (2 ^ 26 * 2 ^ 60 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have : (Fintype.card Digest : ℝ) = 2 ^ 512 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
    show 1 / (Fintype.card Digest : ℝ) ≤ _
    rw [this, e]
theorem total_of (hA : AgainstQuantum) : Total := by
  intro p π _ _ enc mat H E A NG N L a q d h s c e m μ co he hL caps ha W B F s₀ c₀ e₀ m₀ μ₀ hs hc he' hm hμ
  have ⟨hN, hT, _, hr, _, hs', hl, _⟩ := co
  have main := hA p π enc mat H E A NG N L a q d h ⟨by omega, by omega, by omega, he⟩ hL caps ha
  have t : (0 : ℝ) ≤ 1 / 2 ^ 299 := by positivity
  have l₁ : ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (forger p.C B i) ≤ 2 ^ 10 * s := (sum_le_card_nsmul _ _ _ fun i _ => hs i).trans (by
    rw [nsmul_eq_mul]; gcongr; exact_mod_cast (card_le_univ _).trans (by simpa using hN))
  have hl' : (π.slots : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hl
  have l₂ : ∑ y : Tag π.seats × Slot π, π.kem.cca Env.closed (distinguisher p.C B y.1 y.2) ≤ 50 * 2 ^ 30 * c :=
    (sum_le_card_nsmul _ _ _ fun y _ => hc y.1 y.2).trans (by
      rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hs']; push_cast; gcongr)
  have l₃ : (2 * π.seats * π.slots : ℝ) * π.failure ≤ 50 * 2 ^ 30 * π.failure := by
    have : 0 ≤ π.failure := Env.pr_nonneg _ _
    rw [hs']; gcongr; push_cast; linarith
  have l₄ := (rooted_mono p π a (e₁ := collisions p q d h a) (e₂ := h / 2 ^ 256) (e₃ := chains p π q d h a) (x := 2 * √((d : ℝ) * q / 2 ^ 256))
    (b' := NG * (e + N * (m + μ + 1 / 2 ^ 299))) (by positivity) (show ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (F g)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (F g) τ)) +
      NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) ≤ _ from by
    have := sum_le_card_nsmul (range NG) _ (e + N * m) fun g _ => add_le_add (he' g) ((sum_le_card_nsmul (range N) _ m fun τ _ => hm g τ).trans_eq
      (by rw [card_range, nsmul_eq_mul]))
    rw [card_range, nsmul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg N)) (Nat.cast_nonneg NG)
    rw [div_eq_mul_one_div (N : ℝ)]
    generalize (1 : ℝ) / 2 ^ 299 = u
    linarith)).trans ((priced p π q d h a co).2 _ (by positivity))
  unfold Below linkTerms at main
  generalize (1 : ℝ) / 2 ^ 299 = u at l₄ ⊢
  dsimp only at main
  linarith
theorem chain_ge (z : HashChain.Sizes) {ε c δ n m x : ℝ} (h₀ : 0 ≤ ε) (x₀ : 0 ≤ x) (hx : x ≤ δ * c) (n₀ : 0 ≤ n) : 4 * x * ε ≤ chainBound z ε c δ n m := by
  have : 4 * x * ε = (2 * √x * √ε) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt x₀, Real.sq_sqrt h₀]; norm_num
  rw [this]
  refine pow_le_pow_left₀ (by positivity) (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)) 2
  gcongr
  exact le_add_of_nonneg_right (by positivity)
theorem large : Large := by
  intro p π q' d h a e₃
  have one : 4 * ((d : ℝ) * q') * Late.share p ≤ e₃ := le_min (chain_ge _ (share_nonneg p) (by positivity)
    (by gcongr <;> exact le_add_of_nonneg_right (by positivity)) (by positivity)) (chain_ge _ (share_nonneg p) (by positivity) le_rfl (by positivity))
  refine ⟨one, fun hq hd => ?_⟩
  have hq : (2 ^ 96 : ℝ) ≤ q' := by exact_mod_cast hq
  have hd : (2 ^ 96 : ℝ) ≤ d := by exact_mod_cast hd
  have two {k : ℕ} {y : ℝ} (hk : k ≤ p.T.choose (min (p.f + 1) (p.T / 2))) (hy : y ≤ 4 * (2 ^ 96 * 2 ^ 96) * (k * 16 ^ 6 / (q : ℝ) ^ 16)) : y ≤ e₃ := by
    refine hy.trans (le_trans ?_ one)
    unfold Late.share
    gcongr
    exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  refine ⟨fun hT hf => two (k := 2 ^ 114) ?_ (by norm_num [q]), fun hT hf => two (k := 2 ^ 124) ?_ (by norm_num [q]),
    fun hT hf => two (k := 2 ^ 150) ?_ (by norm_num [q]), fun hT hf => two (k := 2 ^ 150) ?_ (by norm_num [q])⟩
  all_goals rw [hT, hf, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem chain_near (z : HashChain.Sizes) {ε r c δ n m : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ r ^ 2) (r₀ : 1 / 2 ^ 130 ≤ r) (c₀ : 0 ≤ c) (c₁ : c ≤ 2 ^ 96)
    (δ₀ : 0 ≤ δ) (δ₁ : δ ≤ 2 ^ 96) (n₀ : 0 ≤ n) (n₁ : n ≤ 2 ^ 99) (m₀ : 0 ≤ m) (m₁ : m ≤ 2 ^ 98) (γ₀ : 0 ≤ z.γ) (γ₁ : z.γ ≤ (1 / 2 ^ 256) ^ 2)
    (ν₁ : ((z.R : ℝ) + z.l) * z.ν + 2 ≤ (2 ^ 18) ^ 2) (ν₂ : (z.ν : ℝ) + 1 ≤ (2 ^ 11) ^ 2) : chainBound z ε c δ n m ≤ (2 ^ 97 * r * (9 / 8)) ^ 2 := by
  have r₁ : 0 < r := lt_of_lt_of_le (by positivity) r₀
  have a₁ : √((c + n) * z.γ) ≤ 1 / 2 ^ 206 := root_le (by positivity) ((mul_le_mul (add_le_add c₁ n₁) γ₁ γ₀ (by positivity)).trans (by norm_num))
  have a₂ : √(δ * c) ≤ 2 ^ 96 := root_le (by positivity) (by rw [sq]; gcongr)
  have a₃ := root_le r₁.le h₁
  have a₄ := root_le (by positivity) ν₁
  have a₅ := root_le (by positivity) ν₂
  have b₁ : m * ε ≤ (2 ^ 49 * r) ^ 2 := (mul_le_mul m₁ h₁ h₀ (by positivity)).trans_eq (by ring)
  have a₆ := root_le (by positivity) b₁
  unfold chainBound
  dsimp only
  set A := 2 * √(δ * c) * (√ε + √((z.R + z.l) * z.ν + 2) * √((c + n) * z.γ)) + n * √(z.ν + 1) * √((c + n) * z.γ)
  have hA : A ≤ 2 ^ 97 * r * (17 / 16) := by
    calc A ≤ 2 * 2 ^ 96 * (r + 2 ^ 18 * (1 / 2 ^ 206)) + 2 ^ 99 * 2 ^ 11 * (1 / 2 ^ 206) := by unfold A; gcongr
      _ ≤ _ := by linarith
  have A₀ : 0 ≤ A := by positivity
  have a₇ : √(m * ε + 2 * A * √(m * ε)) ≤ 2 ^ 97 * r * (1 / 16) := root_le (by positivity) (by
    calc _ ≤ (2 ^ 49 * r) ^ 2 + 2 * (2 ^ 97 * r * (17 / 16)) * (2 ^ 49 * r) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg r])
  calc _ ≤ (2 ^ 97 * r * (17 / 16) + 2 ^ 97 * r * (1 / 16)) ^ 2 := by gcongr
    _ = _ := by ring
theorem middle : Middle := by
  intro p π q' d h a hN hr hq hd hh ha
  have hb : busy p ≤ 16842816 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show p.N + 2 ≤ 1026 by omega) 2)
  have hc : (chained p π : ℝ) ≤ 2 ^ 38 := by
    exact_mod_cast (show chained p π ≤ 2 ^ 38 by simp only [chained, Late.perMove, Fintype.card_prod, Fintype.card_fin]; omega)
  have hp : (parted p : ℝ) ≤ 2 ^ 26 := by exact_mod_cast (show parted p ≤ 2 ^ 26 by unfold parted; omega)
  have hr : (p.rows : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hr
  have hq : (q' : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have ha : (a : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have n₁ : (chained p π : ℝ) * a ≤ 2 ^ 38 * 2 ^ 60 := by gcongr
  have m₁ : (parted p : ℝ) * a ≤ 2 ^ 26 * 2 ^ 60 := by gcongr
  have near {t f k₁ k₂ : ℕ} {r : ℝ} (hT : p.T = t) (hf : p.f = f) (e₁ : t.choose (min (f + 2) (t / 2)) ≤ k₁) (e₂ : t.choose (min (f + 1) (t / 2)) ≤ k₂)
      (h₁ : ((k₁ : ℝ) * 2 ^ 24 + k₂ * 16 ^ 6) / (q : ℝ) ^ 16 ≤ r ^ 2) (r₀ : 1 / 2 ^ 130 ≤ r)
      (ν₁ : (1 + (7 * (10 + 30) + (f + 2) ^ 2 * (7 + 1))) * (2 * (f + 1) * (t + 1) ^ 2 + 4 + 1) + 2 ≤ (2 ^ 18) ^ 2)
      (ν₂ : 2 * (f + 1) * (t + 1) ^ 2 + 4 + 1 + 1 ≤ (2 ^ 11) ^ 2) : chains p π q' d h a ≤ (2 ^ 97 * r * (9 / 8)) ^ 2 := by
    refine (min_le_right _ _).trans <| chain_near _ (share_nonneg p) (le_trans ?_ h₁) r₀ (by positivity) hq (by positivity) hd (by positivity)
      (by linarith) (by positivity) (by linarith) (one_div_nonneg.2 (Nat.cast_nonneg _)) ?_ ?_ ?_
    · rw [Late.share, hT, hf]; gcongr
    · have card : (Fintype.card Digest : ℝ) = 2 ^ 512 := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
      show 1 / (Fintype.card Digest : ℝ) ≤ _
      rw [card, div_pow, one_pow, ← pow_mul]
    · show ((1 : ℕ) + (7 * (10 + 30) + (p.f + 2) ^ 2 * (7 + 1) : ℕ) : ℝ) * (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) + 2 ≤ _
      rw [hT, hf]; exact_mod_cast ν₁
    · show ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1 ≤ _
      rw [hT, hf]; exact_mod_cast ν₂
  refine ⟨fun hT hf => (near (k₁ := 1095067153187962886461165020) (k₂ := 580717429720889409486981450) (r := 10 / 2 ^ 130) hT hf ?_ ?_
      (by norm_num [q]) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num),
    fun hT hf => (near (k₁ := 43770022917282338064398441828628000) (k₂ := 22657423627769680880394487534819200) (r := 8 / 2 ^ 117) hT hf ?_ ?_
      (by norm_num [q]) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩
  all_goals rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
end Gyre.Records.Typed.Lifted
