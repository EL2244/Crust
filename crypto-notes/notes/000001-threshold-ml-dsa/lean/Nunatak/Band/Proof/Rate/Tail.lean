import Nunatak.Band.Proof.Rate.Numbers
import Nunatak.Proof.Rare
/-! # A product bound on the two tails

Draw `ψ` and `ψ'` uniformly, and fix for each coordinate a set of values that may put it in the band, and for each coordinate
of `ψ'` a set of values that may give it a hint. A draw *fits* if every coordinate lies in its window, at most 190 lie in
their band sets and at most 55 in their hint sets. Its chance is at least the chance of the windows less two tails, and
each tail is a mean of a product over independent coordinates, bounded by `1 + u ≤ e^u`. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Finset Common
open Nunatak (inner card_inner)
open scoped BigOperators

section Product
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]

/-- The mean of a product over independent uniform coordinates is the product of the means. -/
theorem expect_pi_prod (f : ι → α → ℝ) : 𝔼 x : ι → α, ∏ j, f j (x j) = ∏ j, 𝔼 a, f j a := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum, Fintype.card_fun]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Nat.cast_pow]

/-- The weight of a draw: `s` to the count of coordinates in their sets if every coordinate lies in the window, and else
`0`. -/
def weight (W : Finset α) (Z : ι → Finset α) (s : ℝ) (x : ι → α) : ℝ :=
  if ∀ j, x j ∈ W then s ^ #{j | x j ∈ Z j} else 0

theorem weight_eq_prod (W : Finset α) (Z : ι → Finset α) (s : ℝ) (x : ι → α) :
    weight W Z s x = ∏ j, (if x j ∈ W then (if x j ∈ Z j then s else 1) else 0) := by
  unfold weight
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun j _ => if_pos (h j)), Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one]
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (mem_univ j) (if_neg hj)).symm

theorem weight_nonneg (W : Finset α) (Z : ι → Finset α) {s : ℝ} (hs : 0 ≤ s) (x : ι → α) : 0 ≤ weight W Z s x := by
  unfold weight
  split_ifs
  · positivity
  · exact le_rfl

theorem expect_coord (W Z : Finset α) (s : ℝ) :
    𝔼 a, (if a ∈ W then (if a ∈ Z then s else 1) else 0 : ℝ) = (#W + (s - 1) * #(W ∩ Z)) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  have e : ∀ a, (if a ∈ W then (if a ∈ Z then s else 1) else 0 : ℝ) =
      (if a ∈ W then 1 else 0) + (s - 1) * (if a ∈ W ∩ Z then 1 else 0) := by
    intro a
    by_cases hW : a ∈ W <;> by_cases hZ : a ∈ Z <;> simp [hW, hZ]
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- The mean weight is a product over the coordinates. -/
theorem expect_weight (W : Finset α) (Z : ι → Finset α) (s : ℝ) :
    𝔼 x, weight W Z s x = ∏ j, ((#W + (s - 1) * #(W ∩ Z j)) / Fintype.card α) := by
  simp only [weight_eq_prod]
  refine (expect_pi_prod (fun j a => if a ∈ W then (if a ∈ Z j then s else 1) else 0)).trans ?_
  simp only [expect_coord]

/-- **The product bound.** For `s ≥ 1` the mean weight is at most the chance of the window times
`exp((s - 1) Σ_j #(W ∩ Z_j) / #W)`. -/
theorem expect_weight_le (W : Finset α) (Z : ι → Finset α) {s : ℝ} (hs : 1 ≤ s) (hW : 0 < #W) :
    𝔼 x, weight W Z s x ≤
      ((#W : ℝ) / Fintype.card α) ^ Fintype.card ι * Real.exp ((s - 1) * (∑ j, (#(W ∩ Z j) : ℝ)) / #W) := by
  rw [expect_weight]
  have hW' : (0 : ℝ) < #W := by exact_mod_cast hW
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have f : ∀ j, ((#W : ℝ) + (s - 1) * #(W ∩ Z j)) / Fintype.card α ≤
      (#W : ℝ) / Fintype.card α * Real.exp ((s - 1) * #(W ∩ Z j) / #W) := by
    intro j
    have h1 := Real.add_one_le_exp ((s - 1) * #(W ∩ Z j) / #W)
    have e : ((#W : ℝ) + (s - 1) * #(W ∩ Z j)) / Fintype.card α =
        (#W : ℝ) / Fintype.card α * ((s - 1) * #(W ∩ Z j) / #W + 1) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∏ j, ((#W : ℝ) + (s - 1) * #(W ∩ Z j)) / Fintype.card α ≤
        ∏ j, ((#W : ℝ) / Fintype.card α * Real.exp ((s - 1) * #(W ∩ Z j) / #W)) :=
        Finset.prod_le_prod₀ (fun j _ => div_nonneg (add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by linarith) (Nat.cast_nonneg _))) hN.le) (fun j _ => f j)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.mul_sum,
          Finset.sum_div]

/-- With `s = 1` the mean weight is the chance of the window. -/
theorem expect_weight_one (W : Finset α) (Z : ι → Finset α) :
    𝔼 x, weight W Z 1 x = ((#W : ℝ) / Fintype.card α) ^ Fintype.card ι := by
  rw [expect_weight]
  simp only [sub_self, zero_mul, add_zero, Finset.prod_const, Finset.card_univ]

end Product

section Lin
variable {β : Type} [Fintype β]

theorem expect_lin_left (f1 f2 : β → ℝ) (a b c d e : ℝ) :
    𝔼 x, (f1 x * a - d * f2 x * b - e * f1 x * c) = (𝔼 x, f1 x) * a - d * (𝔼 x, f2 x) * b - e * (𝔼 x, f1 x) * c := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem expect_lin_right (g1 g2 g3 : β → ℝ) (a b c : ℝ) :
    𝔼 x, (a * g1 x - b * g2 x - c * g3 x) = a * (𝔼 x, g1 x) - b * (𝔼 x, g2 x) - c * (𝔼 x, g3 x) := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Lin

/-- A draw fits: every coordinate lies in its window, at most 190 lie in their band sets, and at most 55 in their hint
sets. -/
def Fits (Zs : Fin (5 * 256) → Finset Fq) (Rs Hs : Fin (6 * 256) → Finset Fq) (ψ : Fin (5 * 256) → Fq)
    (ψ' : Fin (6 * 256) → Fq) : Prop :=
  (∀ i, ψ i ∈ inner 1758) ∧ (∀ k, ψ' k ∈ inner 3390) ∧ #{i | ψ i ∈ Zs i} + #{k | ψ' k ∈ Rs k} ≤ 190 ∧
    #{k | ψ' k ∈ Hs k} ≤ 55

theorem pow_tail {c d : ℝ} (hcd : c * d = 1) (hd : 1 ≤ d) {k m : ℕ} (h : k ≤ m) : 1 ≤ c ^ k * d ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc, ← mul_pow, hcd, one_pow, one_mul]
  exact one_le_pow₀ hd

/-- The chance of a fit is at least the chance of the windows less the two tails, pointwise. -/
theorem fits_lower (Zs : Fin (5 * 256) → Finset Fq) (Rs Hs : Fin (6 * 256) → Finset Fq) (ψ : Fin (5 * 256) → Fq)
    (ψ' : Fin (6 * 256) → Fq) :
    weight (inner 1758) Zs 1 ψ * weight (inner 3390) Rs 1 ψ' -
      (8 / 9) ^ 191 * weight (inner 1758) Zs (9 / 8) ψ * weight (inner 3390) Rs (9 / 8) ψ' -
      (3 / 4) ^ 56 * weight (inner 1758) Zs 1 ψ * weight (inner 3390) Hs (4 / 3) ψ' ≤
      if Fits Zs Rs Hs ψ ψ' then 1 else 0 := by
  have hR : 0 ≤ (if Fits Zs Rs Hs ψ ψ' then 1 else 0 : ℝ) := by split_ifs <;> norm_num
  unfold weight
  by_cases hz : ∀ i, ψ i ∈ inner 1758
  · by_cases hr : ∀ k, ψ' k ∈ inner 3390
    · simp only [if_pos hz, if_pos hr, one_pow, mul_one]
      have p1 : (0 : ℝ) ≤ (8 / 9) ^ 191 * (9 / 8) ^ #{i | ψ i ∈ Zs i} * (9 / 8) ^ #{k | ψ' k ∈ Rs k} := by positivity
      have p2 : (0 : ℝ) ≤ (3 / 4) ^ 56 * (4 / 3) ^ #{k | ψ' k ∈ Hs k} := by positivity
      by_cases hb : #{i | ψ i ∈ Zs i} + #{k | ψ' k ∈ Rs k} ≤ 190
      · by_cases hh : #{k | ψ' k ∈ Hs k} ≤ 55
        · rw [if_pos ⟨hz, hr, hb, hh⟩]
          linarith
        · have t := pow_tail (c := 3 / 4) (d := 4 / 3) (by norm_num) (by norm_num) (not_le.1 hh)
          linarith
      · have t := pow_tail (c := 8 / 9) (d := 9 / 8) (by norm_num) (by norm_num) (not_le.1 hb)
        rw [pow_add] at t
        linarith [show (8 / 9 : ℝ) ^ 191 * ((9 / 8) ^ #{i | ψ i ∈ Zs i} * (9 / 8) ^ #{k | ψ' k ∈ Rs k}) =
          (8 / 9) ^ 191 * (9 / 8) ^ #{i | ψ i ∈ Zs i} * (9 / 8) ^ #{k | ψ' k ∈ Rs k} by ring]
    · simp only [if_pos hz, if_neg hr, mul_zero, sub_zero]
      exact hR
  · simp only [if_neg hz, mul_zero, zero_mul, sub_zero]
    exact hR


/-! ## The rate of a fit -/

theorem card_windowZ : #(inner 1758) = 8376901 := by rw [card_inner _ (by norm_num)] <;> rfl
theorem card_windowR : #(inner 3390) = 8373637 := by rw [card_inner _ (by norm_num)] <;> rfl
theorem card_fq : (Fintype.card Fq : ℝ) = 8380417 := by rw [ZMod.card]; norm_num [q]

/-- The chance of a fit is at least the chance of the windows less the two tails. -/
theorem fits_ge (Zs : Fin (5 * 256) → Finset Fq) (Rs Hs : Fin (6 * 256) → Finset Fq) :
    (8376901 / 8380417 : ℝ) ^ 1280 * (8373637 / 8380417 : ℝ) ^ 1536 -
      (8 / 9) ^ 191 * ((8376901 / 8380417 : ℝ) ^ 1280 * Real.exp (1 / 8 * (∑ i, (#(inner 1758 ∩ Zs i) : ℝ)) / 8376901)) *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 8 * (∑ k, (#(inner 3390 ∩ Rs k) : ℝ)) / 8373637)) -
      (3 / 4) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 3 * (∑ k, (#(inner 3390 ∩ Hs k) : ℝ)) / 8373637)) ≤
      𝔼 ψ' : Fin (6 * 256) → Fq, 𝔼 ψ : Fin (5 * 256) → Fq, (if Fits Zs Rs Hs ψ ψ' then (1 : ℝ) else 0) := by
  have cZ : ((#(inner 1758) : ℕ) : ℝ) = 8376901 := by rw [card_windowZ]; norm_num
  have cR : ((#(inner 3390) : ℕ) : ℝ) = 8373637 := by rw [card_windowR]; norm_num
  have c5 : Fintype.card (Fin (5 * 256)) = 1280 := by simp
  have c6 : Fintype.card (Fin (6 * 256)) = 1536 := by simp
  have ePZ : 𝔼 ψ : Fin (5 * 256) → Fq, weight (inner 1758) Zs 1 ψ = (8376901 / 8380417 : ℝ) ^ 1280 := by
    rw [expect_weight_one, cZ, card_fq, c5]
  have ePR : 𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Rs 1 ψ' = (8373637 / 8380417 : ℝ) ^ 1536 := by
    rw [expect_weight_one, cR, card_fq, c6]
  have bZ := expect_weight_le (ι := Fin (5 * 256)) (inner 1758) Zs (s := 9 / 8) (by norm_num) (by rw [card_windowZ]; norm_num)
  rw [cZ, card_fq, c5, show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num] at bZ
  have bR := expect_weight_le (ι := Fin (6 * 256)) (inner 3390) Rs (s := 9 / 8) (by norm_num) (by rw [card_windowR]; norm_num)
  rw [cR, card_fq, c6, show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num] at bR
  have bH := expect_weight_le (ι := Fin (6 * 256)) (inner 3390) Hs (s := 4 / 3) (by norm_num) (by rw [card_windowR]; norm_num)
  rw [cR, card_fq, c6, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at bH
  have nR : 0 ≤ 𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Rs (9 / 8) ψ' :=
    Finset.expect_nonneg fun _ _ => weight_nonneg _ _ (by norm_num) _
  have m1 := mul_le_mul bZ bR nR (by positivity)
  have lin : (𝔼 ψ' : Fin (6 * 256) → Fq, 𝔼 ψ : Fin (5 * 256) → Fq,
      (weight (inner 1758) Zs 1 ψ * weight (inner 3390) Rs 1 ψ' -
        (8 / 9) ^ 191 * weight (inner 1758) Zs (9 / 8) ψ * weight (inner 3390) Rs (9 / 8) ψ' -
        (3 / 4) ^ 56 * weight (inner 1758) Zs 1 ψ * weight (inner 3390) Hs (4 / 3) ψ')) =
      (𝔼 ψ : Fin (5 * 256) → Fq, weight (inner 1758) Zs 1 ψ) * (𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Rs 1 ψ') -
        (8 / 9) ^ 191 * (𝔼 ψ : Fin (5 * 256) → Fq, weight (inner 1758) Zs (9 / 8) ψ) *
          (𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Rs (9 / 8) ψ') -
        (3 / 4) ^ 56 * (𝔼 ψ : Fin (5 * 256) → Fq, weight (inner 1758) Zs 1 ψ) *
          (𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Hs (4 / 3) ψ') := by
    simp only [expect_lin_left]
    exact expect_lin_right _ _ _ _ _ _
  have t1 : (8 / 9 : ℝ) ^ 191 * (𝔼 ψ : Fin (5 * 256) → Fq, weight (inner 1758) Zs (9 / 8) ψ) *
      (𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Rs (9 / 8) ψ') ≤
      (8 / 9 : ℝ) ^ 191 * ((8376901 / 8380417 : ℝ) ^ 1280 * Real.exp (1 / 8 * (∑ i, (#(inner 1758 ∩ Zs i) : ℝ)) / 8376901)) *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 8 * (∑ k, (#(inner 3390 ∩ Rs k) : ℝ)) / 8373637)) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left m1 (by positivity)
  have t2 : (3 / 4 : ℝ) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 *
      (𝔼 ψ' : Fin (6 * 256) → Fq, weight (inner 3390) Hs (4 / 3) ψ') ≤
      (3 / 4 : ℝ) ^ 56 * (8376901 / 8380417 : ℝ) ^ 1280 *
        ((8373637 / 8380417 : ℝ) ^ 1536 * Real.exp (1 / 3 * (∑ k, (#(inner 3390 ∩ Hs k) : ℝ)) / 8373637)) :=
    mul_le_mul_of_nonneg_left bH (by positivity)
  calc _ ≤ _ := by rw [lin, ePZ, ePR]; linarith
    _ ≤ _ := Finset.expect_le_expect fun ψ' _ => Finset.expect_le_expect fun ψ _ => fits_lower Zs Rs Hs ψ ψ'

/-- The sizes of the sets, summed over the coordinates. -/
theorem sets_le (Zs : Fin (5 * 256) → Finset Fq) (Rs Hs : Fin (6 * 256) → Finset Fq) (δ : Fin (6 * 256) → ℤ)
    (hZ : ∀ i, #(inner 1758 ∩ Zs i) ≤ 2 ^ 19)
    (hR : ∀ k, (#(inner 3390 ∩ Rs k) : ℤ) ≤ 2 ^ 18 + 16 * |δ k|) (hH : ∀ k, (#(inner 3390 ∩ Hs k) : ℤ) ≤ 16 * |δ k|) :
    ∑ i, (#(inner 1758 ∩ Zs i) : ℝ) ≤ 1280 * 2 ^ 19 ∧
      ∑ k, (#(inner 3390 ∩ Rs k) : ℝ) ≤ 1536 * 2 ^ 18 + 16 * ((∑ k, |δ k| : ℤ) : ℝ) ∧
      ∑ k, (#(inner 3390 ∩ Hs k) : ℝ) ≤ 16 * ((∑ k, |δ k| : ℤ) : ℝ) := by
  have c5 : Fintype.card (Fin (5 * 256)) = 1280 := by simp
  have c6 : Fintype.card (Fin (6 * 256)) = 1536 := by simp
  rw [Int.cast_sum]
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ i, (#(inner 1758 ∩ Zs i) : ℝ) ≤ ∑ _i : Fin (5 * 256), (2 ^ 19 : ℝ) :=
          Finset.sum_le_sum (fun i _ => by exact_mod_cast hZ i)
      _ = 1280 * 2 ^ 19 := by rw [Finset.sum_const, Finset.card_univ, c5, nsmul_eq_mul]; norm_num
  · calc ∑ k, (#(inner 3390 ∩ Rs k) : ℝ) ≤ ∑ k, ((2 : ℝ) ^ 18 + 16 * ((|δ k| : ℤ) : ℝ)) :=
          Finset.sum_le_sum (fun k _ => by exact_mod_cast hR k)
      _ = 1536 * 2 ^ 18 + 16 * ∑ k, ((|δ k| : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, c6, nsmul_eq_mul]; norm_num
  · calc ∑ k, (#(inner 3390 ∩ Hs k) : ℝ) ≤ ∑ k, (16 * ((|δ k| : ℤ) : ℝ)) :=
          Finset.sum_le_sum (fun k _ => by exact_mod_cast hH k)
      _ = 16 * ∑ k, ((|δ k| : ℤ) : ℝ) := by rw [← Finset.mul_sum]

/-- **A draw fits with chance at least `1/10`**, if the band sets of `ψ` have at most `2^19` values in the window, those of
`ψ'` at most `2^18 + 16 |δ_k|`, the hint sets at most `16 |δ_k|`, and `Σ_k |δ_k| ≤ 21,504,000`. -/
theorem fits_rate (Zs : Fin (5 * 256) → Finset Fq) (Rs Hs : Fin (6 * 256) → Finset Fq) (δ : Fin (6 * 256) → ℤ)
    (hδ : ∑ k, |δ k| ≤ 21504000) (hZ : ∀ i, #(inner 1758 ∩ Zs i) ≤ 2 ^ 19)
    (hR : ∀ k, (#(inner 3390 ∩ Rs k) : ℤ) ≤ 2 ^ 18 + 16 * |δ k|) (hH : ∀ k, (#(inner 3390 ∩ Hs k) : ℤ) ≤ 16 * |δ k|) :
    1 / 10 ≤ 𝔼 ψ' : Fin (6 * 256) → Fq, 𝔼 ψ : Fin (5 * 256) → Fq, (if Fits Zs Rs Hs ψ ψ' then (1 : ℝ) else 0) := by
  obtain ⟨hX, hY, hW⟩ := sets_le Zs Rs Hs δ hZ hR hH
  have hd : ((∑ k, |δ k| : ℤ) : ℝ) ≤ 21504000 := by exact_mod_cast hδ
  exact (rate_numbers hX (by linarith) (by linarith)).trans (fits_ge Zs Rs Hs)

end Nunatak.Band.RateProof
