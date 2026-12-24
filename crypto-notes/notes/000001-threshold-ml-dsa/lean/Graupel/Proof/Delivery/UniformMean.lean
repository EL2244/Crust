import Graupel.Proof.Figures.PickBase
open Common Graupel.Proof.Figures
/-! # Means over finite groups: onto maps, unions, and a test of product form -/
noncomputable section
namespace Graupel.Luck.Uniform
open Classical Finset Function
open scoped BigOperators ENNReal
variable {A B K J : Type} [Fintype A] [Fintype B] [Fintype K]

/-- An onto additive map takes a uniform value to a uniform value. -/
theorem expect_onto [AddGroup A] [AddGroup B] (j : A →+ B) (onto : Surjective j) (F : B → ℝ) : 𝔼 a, F (j a) = 𝔼 b, F b := by
  choose s hs using onto
  have one (y : B) : 𝔼 a, F (j a + y) = 𝔼 a, F (j a) :=
    Fintype.expect_equiv (Equiv.addRight (s y)) _ _ fun a => by simp [hs]
  calc 𝔼 a, F (j a) = 𝔼 y : B, 𝔼 a, F (j a + y) := ((expect_congr rfl fun y _ => one y).trans (Fintype.expect_const _)).symm
    _ = 𝔼 a, 𝔼 y : B, F (j a + y) := expect_comm ..
    _ = 𝔼 _a : A, 𝔼 b, F b := expect_congr rfl fun a _ => Fintype.expect_equiv (Equiv.addLeft (j a)) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _
theorem expect_pair (F : A × B → ℝ) : 𝔼 x, F x = 𝔼 a, 𝔼 b, F (a, b) := by
  rw [← univ_product_univ, expect_product]
/-- Both parts of an onto map to pairs are uniform and independent. -/
theorem expect_onto_pair [AddGroup A] [AddGroup B] (j : A →+ B × B) (onto : Surjective j) (φ ψ : B → ℝ) :
    𝔼 a, φ (j a).1 * ψ (j a).2 = (𝔼 b, φ b) * 𝔼 b, ψ b := by
  rw [expect_onto j onto fun y => φ y.1 * ψ y.2, expect_pair, Fintype.expect_mul_expect]
/-- The chance that one of several onto maps gives 0. -/
theorem expect_zero_le [AddGroup A] [AddGroup B] [Fintype J] (ok : J → Prop) (j : J → A →+ B)
    (onto : ∀ i, ok i → Surjective (j i)) (bad : A → Prop) (h : ∀ a, bad a → ∃ i, ok i ∧ j i a = 0) :
    𝔼 a, (if bad a then (1 : ℝ) else 0) ≤ Fintype.card J / Fintype.card B := by
  calc _ ≤ 𝔼 a, ∑ i with ok i, (if j i a = 0 then (1 : ℝ) else 0) := expect_le_expect fun a _ => by
        split_ifs with b
        · obtain ⟨i, m, z⟩ := h a b
          exact le_of_eq_of_le (if_pos z).symm (single_le_sum (f := fun i => if j i a = 0 then (1 : ℝ) else 0)
            (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ i, m⟩))
        · exact sum_nonneg fun _ _ => by positivity
    _ = ∑ i with ok i, (1 : ℝ) / Fintype.card B := by
        rw [expect_sum_comm]
        refine sum_congr rfl fun i m => ?_
        rw [expect_onto (j i) (onto i (mem_filter.1 m).2) fun y => if y = 0 then (1 : ℝ) else 0, expect_eq_sum_div_card]
        simp
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _)
/-- A test that reads a through P and the value L k a through f, apart. If two keys mostly give independent uniform
values, the value might as well be uniform. -/
theorem product_near [Nonempty A] [Nonempty B] [Nonempty K] (L : K → A → B) (bad : K × K → Prop)
    (good : ∀ κ, ¬ bad κ → ∀ φ ψ : B → ℝ, 𝔼 a, φ (L κ.1 a) * ψ (L κ.2 a) = (𝔼 b, φ b) * 𝔼 b, ψ b)
    {P : A → ℝ} (hP : ∀ a, |P a| ≤ 1) {f : B → ℝ} (f0 : ∀ b, 0 ≤ f b) (f1 : ∀ b, f b ≤ 1) :
    ((𝔼 k, 𝔼 a, P a * f (L k a)) - (𝔼 a, P a) * 𝔼 b, f b) ^ 2 ≤ 𝔼 κ, if bad κ then (1 : ℝ) else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = 𝔼 b, f b := ⟨_, rfl⟩
  have m0 : 0 ≤ m := hm ▸ expect_nonneg fun b _ => f0 b
  have m1 : m ≤ 1 := hm ▸ expect_le univ_nonempty fun b _ => f1 b
  let h (b : B) : ℝ := f b - m
  have h0 : 𝔼 b, h b = 0 := by rw [expect_sub_distrib, Fintype.expect_const, ← hm, sub_self]
  have h1 (b : B) : |h b| ≤ 1 := abs_le.2 ⟨by linarith [f0 b], by linarith [f1 b]⟩
  have e : (𝔼 k, 𝔼 a, P a * f (L k a)) - (𝔼 a, P a) * m = 𝔼 a, P a * 𝔼 k, h (L k a) := by
    rw [expect_comm, expect_mul, ← expect_sub_distrib]
    refine expect_congr rfl fun a _ => ?_
    rw [← mul_expect, ← mul_sub, expect_sub_distrib, Fintype.expect_const]
  rw [← hm, e]
  refine (expect_mul_sq_le_sq_mul_sq ..).trans ((mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _)
    (expect_le univ_nonempty fun a _ => (sq_le_one_iff_abs_le_one _).2 (hP a))).trans ?_)
  simp only [sq, Fintype.expect_mul_expect]
  rw [expect_comm, expect_pair]
  refine expect_le_expect fun k _ => ?_
  rw [expect_comm]
  refine expect_le_expect fun k' _ => ?_
  split_ifs with b
  · exact expect_le univ_nonempty fun a _ => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_one₀ (h1 _) (abs_nonneg _) (h1 _))
  · rw [good (k, k') b h h, h0, mul_zero]
/-- A mean under the uniform distribution, as a real number. -/
theorem toReal_avg [Nonempty A] {φ : A → ℝ≥0∞} (fin : ∀ a, φ a ≠ ⊤) :
    (avg (unif A) φ).toReal = 𝔼 a, (φ a).toReal := by
  rw [avg_unif, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun a _ => fin a,
    expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
end Graupel.Luck.Uniform
