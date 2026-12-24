import LowerBounds.Exact.Proof.View
import LowerBounds.Exact.Proof.Tuned
/-! # A simulated view passes with chance under 0.1954

The simulation draws `z` and `u` uniformly. Passing needs each coefficient of `z` to pass, 1,048,183 values of `2^20`,
and each low part of `u` to pass, 16 · 523,383 values of `q`. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

theorem E_Pr' {β : Type} (p : Plain β) (F : β → Plain Bool) : E (law p) (fun x => Pr' (F x)) = Pr' (p >>= F) := by
  rw [Pr', prob_bind, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (prob_ne_top _)]
  simp only [E, Pr', ENNReal.toReal_mul]

theorem Pr'_pure_decide (P : Prop) : Pr' (pure (decide P)) = if P then 1 else 0 := by
  rw [Pr', prob_pure_bool]; by_cases h : P <;> simp [h]

/-- The mean over a vector of independent coordinates of a product is the product of means. -/
theorem expect_prod_pi {n : ℕ} {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ) :
    𝔼 v : Fin n → β, ∏ i, g (v i) = (𝔼 b, g b) ^ n := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin,
    div_pow, ← Fintype.prod_sum (fun (_ : Fin n) b => g b), prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]

theorem expect_ite {β : Type} (S : Finset β) (P : β → Prop) [DecidablePred P] :
    (𝔼 y ∈ S, if P y then (1 : ℝ) else 0) = #{y ∈ S | P y} / #S := by
  rw [expect_eq_sum_div_card, sum_boole]

theorem count_z : #{x ∈ span (-524287) 1048576 | zMark 0 x = true} = 1048183 := by
  have h := z_card small_zero true
  rw [if_pos rfl, piece, Finset.filter_congr_decidable] at h
  exact h

theorem count_cell (a : ZMod 16) : #{w ∈ ({w : Fq | |lo w| < 261888 - 196} : Finset Fq) | hi w = a} = 523383 := by
  obtain ⟨n₁, n₂, h, hn, hp⟩ := low_pieces a (e' := 0) (by norm_num)
  rw [← card_span (523776 * a.val + 0 - 261691) (n := 523383) (by norm_num [q])]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  rw [← (hp 0 (by norm_num) s).2.2]
  simp only [mem_filter, mem_univ, true_and, lowMark]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; simp only [Int.cast_zero, sub_zero, ne_eq]; rw [if_pos (by norm_num at h1 ⊢; exact h1)]; simp
  · rintro ⟨h1, h2⟩; refine ⟨?_, h1⟩; by_contra hc; simp only [Int.cast_zero, sub_zero] at h2; rw [if_neg (by norm_num at hc ⊢; exact hc)] at h2; exact h2 rfl

theorem count_low : #{w : Fq | |lo w| < 261888 - 196} = 8374128 := by
  rw [card_eq_sum_card_fiberwise (f := hi) (t := univ) fun _ _ => mem_univ _]
  simp only [count_cell, sum_const, card_univ, ZMod.card, smul_eq_mul]

set_option exponentiation.threshold 2000 in
theorem numbers : ((1048183 : ℝ) / 1048576) ^ 1280 * ((8374128 : ℝ) / 8380417) ^ 1536 ≤ 0.1954 := by norm_num

theorem expect_prod_piFinset {n : ℕ} {β : Type} [DecidableEq β] (S : Finset β) (g : β → ℝ) :
    𝔼 y ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, g (y i) = (𝔼 x ∈ S, g x) ^ n := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, Fintype.card_piFinset, ← Finset.prod_univ_sum
    (fun _ : Fin n => S) (fun _ b => g b), prod_const, prod_const, card_univ, Fintype.card_fin, div_pow, Nat.cast_pow]

theorem seldom (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) :
    chanceOf (simulate (fixedHash H) t mu) (fun v => Passes v.2.2) ≤ 0.1954 := by
  have hD : ∀ v : View, 0 ≤ (if Passes v.2.2 then (1 : ℝ) else 0) ∧ (if Passes v.2.2 then (1 : ℝ) else 0) ≤ 1 :=
    fun v => by split_ifs <;> norm_num
  have e0 : chanceOf (simulate (fixedHash H) t mu) (fun v => Passes v.2.2) =
      E (law (simulate (fixedHash H) t mu)) fun v => if Passes v.2.2 then 1 else 0 := by
    rw [chanceOf, ← E_Pr']; simp only [Pr'_pure_decide]
  rw [e0, law_simulate, boxInt, PMF.monad_map_eq_map, PMF.bind_map, E_bind_unif _ _ hD]
  simp only [Function.comp, E_map_unif, modq_box]
  rw [expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce
    (fun y => 𝔼 u, if Passes (out H mu (flatMarks H t mu y u)).2.2 then (1 : ℝ) else 0)]
  let gz : Fq → ℝ := fun x => if zMark 0 x = true then 1 else 0
  let gu : Fq → ℝ := fun w => if |lo w| < 261888 - 196 then 1 else 0
  have point : ∀ y u, (if Passes (out H mu (flatMarks H t mu y u)).2.2 then (1 : ℝ) else 0) ≤
      (∏ i, gz (y i)) * ∏ k, gu (u k) := by
    intro y u
    have nz : ∀ x, 0 ≤ gz x := fun x => by simp only [gz]; split_ifs <;> norm_num
    have nu : ∀ x, 0 ≤ gu x := fun x => by simp only [gu]; split_ifs <;> norm_num
    split_ifs with h
    · have h1 : ∀ i, gz (y i) = 1 := fun i => if_pos (h.1 i)
      have h2 : ∀ k, gu (u k) = 1 := fun k => by
        have := h.2.1 k
        simp only [out, flatMarks, view, lowMark, sub_zero] at this
        exact if_pos (by by_contra hc; exact this (if_neg hc))
      simp [h1, h2]
    · exact mul_nonneg (prod_nonneg fun i _ => nz _) (prod_nonneg fun k _ => nu _)
  calc _ ≤ 𝔼 y ∈ Fintype.piFinset (fun _ : Fin (5 * 256) => span (-524287) 1048576), 𝔼 u : Vec 6 Fq,
        (∏ i, gz (y i)) * ∏ k, gu (u k) := expect_le_expect fun y _ => expect_le_expect fun u _ => point y u
    _ = (𝔼 x ∈ span (-524287) 1048576, gz x) ^ (5 * 256) * (𝔼 w : Fq, gu w) ^ (6 * 256) := by
        simp only [← mul_expect, ← expect_mul, expect_prod_piFinset, expect_prod_pi]
    _ = ((1048183 : ℝ) / 1048576) ^ 1280 * ((8374128 : ℝ) / 8380417) ^ 1536 := by
        rw [show (𝔼 x ∈ span (-524287) 1048576, gz x) = 1048183 / 1048576 by
          simp only [gz]; rw [expect_ite, count_z, card_span _ (by norm_num [q])]; norm_num,
          show (𝔼 w : Fq, gu w) = 8374128 / 8380417 by
          simp only [gu]; rw [expect_ite, count_low, card_univ, ZMod.card]; norm_num [q]]
    _ ≤ 0.1954 := numbers

end LowerBounds.Exact
