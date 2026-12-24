import Gyre.Band.Proof.Coordinates
import Common.Regularity.Proof.NumSpan
import Common.Regularity.Proof.FourierCount
/-! # Moduli of mean characters, and means of products -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (offset)
open scoped BigOperators

theorem expect_pi {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    𝔼 z : ι → α, ∏ i, f i (z i) = ∏ i, 𝔼 a, f i a := by
  simp only [expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- A place that joins a set with chance at most `c` gives the mixed modulus. -/
theorem expect_mix {p : Fq → Prop} [DecidablePred p] {g : Fq → ℝ} {b c : ℝ} (hb : b ≤ 1) (hg : ∀ x, g x ≤ 1)
    (h : ∀ x, ¬ p x → g x ≤ b) (hc : (#{x | p x} : ℝ) / q ≤ c) : 𝔼 x, g x ≤ (1 - c) * b + c := by
  have e : 𝔼 x : Fq, (b + (1 - b) * if p x then 1 else 0) = b + (1 - b) * (#{x | p x} / q) := by
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card]
  refine (expect_le_expect (g := fun x => b + (1 - b) * if p x then 1 else 0) fun x _ => ?_).trans (e.trans_le ?_)
  · split_ifs with hp
    · linarith [hg x]
    · linarith [h x hp]
  · nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hb)]

theorem card_val_lt (n : ℕ) : #{x : Fq | x.val < n} ≤ n :=
  (card_le_card_of_injOn ZMod.val (t := range n) (fun x hx => by simpa using hx)
    (ZMod.val_injective q).injOn).trans_eq (card_range n)
theorem card_cross (d : Fq) (n : ℕ) : #{x : Fq | Online.lift d x - n < offset d} ≤ n :=
  (card_le_card_of_injOn (fun x => (x - ((offset d : ℤ) : Fq)).val) (t := range n)
    (fun x hx => by
      have := (mem_filter.1 (mem_coe.1 hx)).2
      simp only [Online.lift] at this
      exact mem_coe.2 (mem_range.2 (by dsimp only; omega)))
    fun x _ y _ h => sub_left_injective (ZMod.val_injective q h)).trans_eq (card_range n)

theorem spread_nonneg (η : Fin 32768 → Fq) (x : Fq) : 0 ≤ spread η x := norm_nonneg _
theorem spread_le_one (η : Fin 32768 → Fq) (x : Fq) : spread η x ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans_eq (by simp only [Num.norm_char, Fintype.expect_const])
theorem spread_zero (η : Fin 32768 → Fq) : spread η 0 = 1 := by
  simp [spread]
theorem spread_eq (η : Fin 32768 → Fq) (x : Fq) : spread η x = ‖∑ a, (ZMod.stdAddChar (x * η a) : ℂ)‖ / 32768 := by
  rw [spread, expect_eq_sum_div_card, norm_div, card_univ, Fintype.card_fin]
  norm_num
theorem hat_window (W : ℕ) (hW : W ≤ q) (x : Fq) :
    hat (span 0 W) x = ∑ a : Fin W, (ZMod.stdAddChar (x * (a.val : Fq)) : ℂ) := by
  rw [hat, span, sum_image (span_injOn 0 hW), Fin.sum_univ_eq_sum_range fun j => (ZMod.stdAddChar (x * (j : Fq)) : ℂ)]
  simp
theorem dir_nonneg (W : ℕ) (x : Fq) : 0 ≤ dir W x := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
theorem dir_le_one {W : ℕ} (hW : W ≤ q) (x : Fq) : dir W x ≤ 1 :=
  div_le_one_of_le₀ ((Num.norm_hat_le_card _ x).trans_eq (by rw [card_span 0 hW])) (Nat.cast_nonneg _)
/-- A map that falls by the mask has the modulus of a window. -/
theorem spread_shift {η : Fin 32768 → Fq} {c : Fq} (h : ∀ a, η a = c - (a.val : Fq)) (x : Fq) : spread η x = dir 32768 x := by
  have e : ∑ a, (ZMod.stdAddChar (x * η a) : ℂ) = ZMod.stdAddChar (x * c) * hat (span 0 32768) (-x) := by
    rw [hat_window _ (by norm_num [q]), mul_sum]
    exact sum_congr rfl fun a _ => by rw [← AddChar.map_add_eq_mul, h]; congr 1; ring
  rw [spread_eq, e, norm_mul, Num.norm_char, one_mul, dir, hat_eq, hat_eq, Chars.norm_sumAt_neg]
  norm_num
/-- Parseval's identity for a map that is one to one. -/
theorem spread_parseval {η : Fin 32768 → Fq} (h : Function.Injective η) : ∑ x, spread η x ^ 2 = q / 32768 := by
  have one (x : Fq) : ((‖∑ a, (ZMod.stdAddChar (x * η a) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (ZMod.stdAddChar (x * (η a - η b)) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring
  have all : ((∑ x, ‖∑ a, (ZMod.stdAddChar (x * η a) : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((32768 * q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [one]
    rw [sum_comm]
    refine (sum_congr rfl fun a _ => (sum_comm.trans (?_ : _ = (q : ℂ)))).trans ?_
    · simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, h.eq_iff, Nat.cast_ite,
        Nat.cast_zero, sum_ite_eq, mem_univ, if_true, ZMod.card]
    · rw [sum_const, card_univ, Fintype.card_fin]; push_cast; simp
  simp only [spread_eq, div_pow, ← sum_div, Complex.ofReal_injective all]
  ring

/-- The nonce as a map of the mask, below the value `ξ`. -/
def fall (xi : Fq) (a : Fin 32768) : Fq := nonceOf (xi - 8 * (a.val : Fq))
theorem spread_fall {xi : Fq} (h : ¬ xi.val < 8 * 32767) (x : Fq) : spread (fall xi) x = dir 32768 x :=
  spread_shift (c := nonceOf xi) (fun a => nonceOf_sub xi a.val (by have := a.isLt; omega)) x
/-- The mean squared modulus of these maps. -/
def meanSquare (x : Fq) : ℝ := 𝔼 xi, spread (fall xi) x ^ 2
theorem low_share : (#{x : Fq | x.val < 8 * 32767} : ℝ) / q ≤ 8 * 32767 / q :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_val_lt (8 * 32767)) (Nat.cast_nonneg _)
theorem spread_meanSquare : Spread 32768 (8 * 32767 / q) meanSquare := by
  have sq (xi x : Fq) : spread (fall xi) x ^ 2 ≤ 1 := pow_le_one₀ (spread_nonneg _ _) (spread_le_one _ _)
  refine ⟨⟨by simp [meanSquare, spread_zero], fun x => ⟨expect_nonneg fun _ _ => sq_nonneg _,
    (expect_le_expect fun xi _ => sq xi x).trans_eq (Fintype.expect_const _)⟩⟩, ?_, fun x => ?_⟩
  · simp only [power, pow_one, meanSquare]
    rw [← expect_sum_comm]
    refine (expect_le_expect fun xi _ => (spread_parseval (nonceOf_inj xi)).le).trans_eq ?_
    rw [Fintype.expect_const]; norm_num
  · exact expect_mix (pow_le_one₀ (dir_nonneg _ _) (dir_le_one (by norm_num [q]) x)) (sq · x)
      (fun xi h => by rw [spread_fall h]) low_share
theorem mean_spread_fall (x : Fq) : 𝔼 xi, spread (fall xi) x ≤ mix chiZ (dir 32768) x :=
  expect_mix (dir_le_one (by norm_num [q]) x) (fun _ => spread_le_one _ _) (fun xi h => by rw [spread_fall h])
    (low_share.trans (by unfold chiZ; gcongr; norm_num))
end Gyre.Band
