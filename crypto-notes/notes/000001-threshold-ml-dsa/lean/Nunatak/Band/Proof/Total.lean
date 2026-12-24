import Nunatak.Band.Statement.Total
import Nunatak.Band.Proof.Loss
import Nunatak.Band.Proof.Bound
import Nunatak.Band.Proof.Online.Inside
import Common.LowBits.Mean.Main
/-! # The whole loss as one number -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Common Common.Regularity MeasureTheory
open Finset hiding image
open scoped BigOperators

theorem stockAsks : StockAsks := fun W M c N n L pre S B hB =>
  LowBits.Main.asks W pre S (2 ^ 38) _ N (asksOnce W L N _ (attemptsBounded W M c N n B hB))

theorem small_terms (M : Mac) (N n L : ℕ) (hb : M.blocks = 26) (hF : Fintype.card M.F = 2 ^ 256) (hL : L ≤ 2 ^ 64)
    (hn : n ≤ 2 ^ 128) : (N : ℝ) / 2 ^ 199 + N / 2 ^ 299 + M.loss N n + (LowBits.cone (2 ^ 38) + (2 ^ 38 : ℕ) / 2 ^ 512) +
      N * L / 2 ^ 25600 + 1 / 2 ^ 203 ≤ wholeLoss N := by
  have hc : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have hL' : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hL
  have hn' : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have big : (2 : ℝ) ^ 400 ≤ 2 ^ 25600 := pow_le_pow_right₀ one_le_two (by norm_num)
  have e1 : (N : ℝ) * L / 2 ^ 25600 ≤ N * (2 ^ 64 / 2 ^ 400) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hL' (by positivity) big) hN
  have e2 : (n : ℝ) / 2 ^ 384 ≤ 2 ^ 128 / 2 ^ 384 := div_le_div_of_nonneg_right hn' (by positivity)
  have e3 : (1 : ℝ) / 2 ^ 299 + 26 / 2 ^ 256 + 2 ^ 64 / 2 ^ 400 ≤ 1 / 2 ^ 250 := by
    set_option exponentiation.threshold 512 in norm_num
  have e4 : (2 : ℝ) ^ 128 / 2 ^ 384 + 1 / 2 ^ 256 + 2 ^ 38 / 2 ^ 512 + 1 / 2 ^ 203 ≤ 1 / 2 ^ 202 := by
    set_option exponentiation.threshold 512 in norm_num
  have e5 := mul_le_mul_of_nonneg_left e3 hN
  generalize (N : ℝ) * L / 2 ^ 25600 = tail at e1 ⊢
  unfold wholeLoss Mac.loss
  rw [hb, hF, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_one_div (N : ℝ) (2 ^ 199),
    div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (1 : ℝ) / 2 ^ 299 = a, (26 : ℝ) / 2 ^ 256 = b, (2 : ℝ) ^ 64 / 2 ^ 400 = d, (1 : ℝ) / 2 ^ 250 = f,
    (1 : ℝ) / 2 ^ 199 = g at *
  generalize (2 : ℝ) ^ 128 / 2 ^ 384 = a', (1 : ℝ) / 2 ^ 256 = b', (2 : ℝ) ^ 38 / 2 ^ 512 = d', (1 : ℝ) / 2 ^ 203 = f',
    (1 : ℝ) / 2 ^ 202 = g', (n : ℝ) / 2 ^ 384 = n' at *
  nlinarith

theorem regroup {x e a b c d f g t : ℝ} (h : x ≤ e + (a + b + c + (d + f + g))) (h0 : 0 ≤ t) :
    x ≤ e + d + a + (b + c + (f + g) + t) := by linarith
theorem regroup' {x e a b c d f g t : ℝ} (h : x ≤ e + (a + b + c + (d + f + g)) + t) :
    x ≤ e + d + a + (b + c + (f + g) + t) := by linarith

theorem upperMean_le {f : (H : Bytes → Out) → (Rho → Mat) → ℝ} {F : (Bytes → Out) → ℝ} (m : Measurable F)
    (h : ∀ H, 𝔼 E : Rho → Mat, f H E ≤ F H) : upperMean f ≤ ∫⁻ H, .ofReal (F H) ∂LowBits.Mean.tables :=
  iInf_le_of_le F (iInf_le_of_le m (iInf_le _ h))

theorem total_of (h : Protocol.StandardKey) (hr : RandomExpand) : Total := by
  refine ⟨fun M c N n L pre S B strong hb hF lo hi hn hB => ?_, by
    unfold wholeLoss
    set_option exponentiation.threshold 512 in norm_num⟩
  set real : (Bytes → Out) → ℝ := fun H => 𝔼 E : Rho → Mat, (World.plain H E).Pr (game _ M strong c (B H E))
  set stock : (Bytes → Out) → ℝ := fun H => 𝔼 E : Rho → Mat,
    if strong then (World.plain H E).suf65 false L (toStandard _ c L pre S (B H E))
    else (World.plain H E).euf65 false L (toStandard _ c L pre S (B H E))
  obtain ⟨rest, hrest⟩ : ∃ rest : ℝ,
      rest = N / 2 ^ 299 + M.loss N n + (LowBits.cone (2 ^ 38) + (2 ^ 38 : ℕ) / 2 ^ 512) + N * L / 2 ^ 25600 := ⟨_, rfl⟩
  have tail : (0 : ℝ) ≤ N * L / 2 ^ 25600 := by positivity
  have key : ∀ H, real H ≤ stock H + (1 : ℕ) * LowBits.Mean.share pre L H + (N / 2 ^ 199 + rest) := fun H => by
    have one : ∀ E : Rho → Mat, (World.plain H E).Pr (game _ M strong c (B H E)) ≤
        (if strong then (World.plain H E).suf65 false L (toStandard _ c L pre S (B H E))
          else (World.plain H E).euf65 false L (toStandard _ c L pre S (B H E))) +
        LowBits.atypical (.plain H E) pre Stock.key L + (𝔼 rho, min 1 ((N : ℝ) * lossOf (E rho))) + rest := fun E => by
      have hk := h H E M c N n L (2 ^ 38) (B H E) pre S (hB H E) (by omega)
      dsimp only at hk
      rw [hrest]
      unfold toStandard
      cases strong
      · rw [if_neg Bool.false_ne_true]
        convert regroup hk.1 tail
      · rw [if_pos rfl]
        convert regroup' hk.2
    have m := Finset.expect_le_expect (s := (univ : Finset (Rho → Mat))) fun E _ => one E
    rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_const univ_nonempty] at m
    have r := hr N
    show (𝔼 E : Rho → Mat, _) ≤ (𝔼 E : Rho → Mat, _) + _ * (𝔼 E : Rho → Mat, _) + _
    rw [Nat.cast_one, one_mul]
    linarith
  have t := small_terms M N n L hb hF hi hn
  have r0 : 0 ≤ (N : ℝ) / 2 ^ 199 + rest := by
    have : 0 ≤ LowBits.cone (2 ^ 38) := by unfold LowBits.cone; positivity
    have : 0 ≤ M.loss N n := by unfold Mac.loss; positivity
    rw [hrest]
    positivity
  rw [← tsub_le_iff_right]
  refine le_iInf fun G => le_iInf fun mG => le_iInf fun hG => ?_
  rw [tsub_le_iff_right]
  obtain ⟨F, mF, hF', b⟩ := LowBits.Mean.outer pre L 1 real G _ lo hi r0 mG fun H => (key H).trans (by
    have : stock H ≤ G H := hG H
    linarith)
  refine (upperMean_le mF hF').trans (b.trans (add_le_add le_rfl ?_))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_one]
  generalize (N : ℝ) * L / 2 ^ 25600 = u at t hrest
  linarith
end Nunatak.Band.Protocol
