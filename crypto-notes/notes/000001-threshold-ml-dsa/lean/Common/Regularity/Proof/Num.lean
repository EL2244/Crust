import Common.Regularity.Proof.NumPower

/-! # The mean of eps over a uniform matrix is at most 2^-189

The term for two slots carries the bound. Each term for three slots or more is at most 2^-205. -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset
open scoped BigOperators

theorem power_nonneg {psi : Fq → ℝ} (h : Shape psi) (m : ℕ) : 0 ≤ power psi m :=
  sum_nonneg fun x _ => pow_nonneg (h.2 x).1 m

theorem power_anti {psi : Fq → ℝ} (h : Shape psi) {m m' : ℕ} (hm : m ≤ m') : power psi m' ≤ power psi m :=
  sum_le_sum fun x _ => pow_le_pow_of_le_one (h.2 x).1 (h.2 x).2 hm

/-- Bounds on the sums of m-th powers serve each larger exponent. -/
theorem factor_le {m m' : ℕ} (hm : m ≤ m') {a b : ℝ} (ha : power psiY m ≤ a) (hb : power psiW m ≤ b) (s : ℕ) :
    (power psiY m' ^ 5 * power psiW m' ^ 6 / q ^ 5) ^ s ≤ (a ^ 5 * b ^ 6 / q ^ 5) ^ s := by
  have y0 := power_nonneg shapes.1 m'
  have w0 := power_nonneg shapes.2.1 m'
  have hy := (power_anti shapes.1 hm).trans ha
  have hw := (power_anti shapes.2.1 hm).trans hb
  have a0 := y0.trans hy
  generalize power psiY m' = y at *
  generalize power psiW m' = w at *
  gcongr

theorem choose_mul_le {X Z : ℝ} {s s₀ : ℕ} (hs : s₀ ≤ s) (X0 : 0 ≤ X) (X1 : 256 * X ≤ 1) (h : Z ≤ X ^ s) :
    Nat.choose 256 s * Z ≤ (256 * X) ^ s₀ := by
  have c : (Nat.choose 256 s : ℝ) ≤ 256 ^ s := by exact_mod_cast Nat.choose_le_pow 256 s
  calc Nat.choose 256 s * Z ≤ Nat.choose 256 s * X ^ s := by gcongr
    _ ≤ 256 ^ s * X ^ s := by gcongr
    _ = (256 * X) ^ s := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) X1 hs

theorem term_le {s : ℕ} (h3 : 3 ≤ s) (h : s ≤ 256) :
    Nat.choose 256 s * (power psiY (256 / s) ^ 5 * power psiW (256 / s) ^ 6 / q ^ 5) ^ s ≤ (1 / 2 ^ 205 : ℝ) := by
  obtain ⟨-, ⟨y32, w32⟩, ⟨y2, w2⟩, y1, w1⟩ := powers
  have hs : 0 < s := by omega
  by_cases h8 : s ≤ 8
  · refine (choose_mul_le h3 (by positivity) (by norm_num [q])
      (factor_le ((Nat.le_div_iff_mul_le hs).2 (by omega)) y32 w32 s)).trans (by norm_num [q])
  by_cases h128 : s ≤ 128
  · refine (choose_mul_le (show 9 ≤ s by omega) (by positivity) (by norm_num [q])
      (factor_le ((Nat.le_div_iff_mul_le hs).2 (by omega)) y2 w2 s)).trans (by norm_num [q])
  have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
  have f := (factor_le (m := 1) (m' := 256 / s) ((Nat.le_div_iff_mul_le hs).2 (by omega)) y1 w1 s).trans
    (pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 129 ≤ s by omega))
  have y0 := power_nonneg shapes.1 (256 / s)
  have w0 := power_nonneg shapes.2.1 (256 / s)
  generalize power psiY (256 / s) = y at *
  generalize power psiW (256 / s) = w at *
  generalize (Nat.choose 256 s : ℝ) = k at *
  exact (mul_le_mul c f (by positivity) (by positivity)).trans (by norm_num [q])

/-- The value of a uniform function at one point is uniform. -/
theorem expect_apply {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (i : ι) (f : α → ℝ) :
    𝔼 E : ι → α, f (E i) = 𝔼 a, f a := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i fun _ => α) (fun E => f (E i)) (fun p => f p.1)
    fun _ => rfl).trans ?_
  rw [← univ_product_univ, expect_product]
  exact expect_congr rfl fun a _ => Fintype.expect_const (f a)

theorem expect_expect_apply {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Nonempty α]
    (f : α → ℝ) : 𝔼 E : ι → α, (𝔼 i, f (E i)) / 2 = (𝔼 a, f a) / 2 := by
  rw [← expect_div, expect_comm, expect_congr rfl fun i _ => expect_apply i f, Fintype.expect_const]

end Common.Regularity.Num

namespace Common.Regularity
open Finset _root_.Common.Regularity.Num

theorem meanEps (h : Mean) : MeanEps := by
  refine (h psiY psiW (1 / 62) shapes.1 shapes.2.1 shapes.2.2).trans ?_
  obtain ⟨⟨y128, w128⟩, -⟩ := powers
  have y0 := power_nonneg shapes.1 256
  have y256 := (power_anti shapes.1 (show 128 ≤ 256 by norm_num)).trans y128
  have one : 256 * (power psiY 256 / q) ^ 5 * ((1 + q * (1 / 62 : ℝ) ^ 128) ^ 6 - 1) ≤ 1 / 2 ^ 205 := by
    have p : (0 : ℝ) ≤ (1 + q * (1 / 62 : ℝ) ^ 128) ^ 6 - 1 :=
      sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    generalize power psiY 256 = y at *
    refine le_trans (b := 256 * (1.1 / q) ^ 5 * ((1 + q * (1 / 62 : ℝ) ^ 128) ^ 6 - 1)) (by gcongr) ?_
    norm_num [q]
  have two : Nat.choose 256 2 * (power psiY (256 / 2) ^ 5 * power psiW (256 / 2) ^ 6 / q ^ 5) ^ 2 ≤
      (32640 * (1.1 ^ 5 * 4.1 ^ 6 / q ^ 5) ^ 2 : ℝ) := by
    rw [show Nat.choose 256 2 = 32640 by rw [Nat.choose_two_right], Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (factor_le le_rfl y128 w128 2) (by norm_num)
  have rest := sum_le_card_nsmul (Ioc 2 256) _ _ fun s hs => term_le (mem_Ioc.1 hs).1 (mem_Ioc.1 hs).2
  rw [← add_sum_Ioc_eq_sum_Icc (by norm_num)]
  refine (add_le_add one (add_le_add two rest)).trans ?_
  rw [Nat.card_Ioc]
  norm_num [q]

end Common.Regularity
