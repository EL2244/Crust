import Graupel.Proof.Delivery.HintCounts
/-! # Graupel: two more tools for the counts

The law of a sum of two parts on different types, and sums of digits read from the top of a packed number. -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset
open scoped BigOperators

theorem expect_one {Ω : Type} [Fintype Ω] (φ : Ω → ℝ) : 𝔼 d : Fin 1 → Ω, φ (d 0) = 𝔼 ω, φ ω :=
  Fintype.expect_equiv (Equiv.funUnique (Fin 1) Ω) _ _ fun _ => rfl
theorem mass_pair {α β : Type} [Fintype α] [Fintype β] (A : α → ℕ) (B : β → ℕ) (j : ℕ) :
    mass (fun ω : α × β => A ω.1 + B ω.2) 1 j = conv (fun i => 𝔼 a, ind (A a = i)) (fun i => 𝔼 b, ind (B b = i)) j := by
  simp only [mass, Fin.sum_univ_one, conv, expect_mul_expect]
  rw [expect_one fun ω : α × β => ind (A ω.1 + B ω.2 = j), ← univ_product_univ, expect_product, ← expect_sum_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun b _ => ?_
  simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
  split_ifs <;> first | rfl | omega

theorem pack_div {b L y : ℕ} {d : ℕ → ℕ} (hy : y ≤ L) (h : ∀ j < L, d j < b) :
    pack b L d / b ^ y = pack b (L - y) fun j => d (y + j) := by
  have low : pack b y d < b ^ y := pack_lt fun j hj => h j (by omega)
  have e : pack b L d = pack b y d + b ^ y * pack b (L - y) fun j => d (y + j) := by
    rw [pack, ← sum_range_add_sum_Ico _ hy, sum_Ico_eq_sum_range, pack, pack, mul_sum]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [pow_add]; ring)
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt low, zero_add]
/-- The sum of the first x digits, as the sum of all digits less the sum of those from x on. -/
def upTo (N all x : ℕ) : ℕ := all - (N >>> (129 * x)) % (2 ^ 129 - 1)
theorem Holds.total_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℕ} {L n N ε x : ℕ} (h : Holds f L n N ε) (hx : x ≤ L) :
    Hint.total N x = upTo N (Hint.total N L) x := by
  obtain ⟨d, rfl, lo, -⟩ := h
  have small (j : ℕ) (hj : j < L) : d j < 2 ^ 129 := by
    have := (lo j hj).trans (mul_le_mul_of_nonneg_left (mass_le f _ j) (by norm_num))
    exact_mod_cast this.trans_lt (by norm_num : (2 : ℝ) ^ 64 * 1 < 2 ^ 129)
  have few : ∑ j ∈ range L, d j < 2 ^ 129 - 1 := by
    have : ((∑ j ∈ range L, d j : ℕ) : ℝ) ≤ 2 ^ 64 * ∑ j ∈ range L, mass f n j := by
      rw [mul_sum, Nat.cast_sum]
      exact sum_le_sum fun j hj => lo j (mem_range.1 hj)
    have := this.trans (mul_le_mul_of_nonneg_left (sum_mass_le f n L) (by norm_num))
    have : ∑ j ∈ range L, d j ≤ 2 ^ 64 * 1 := by exact_mod_cast this
    exact this.trans_lt (by norm_num)
  have parts : ∑ j ∈ range L, d j = ∑ j ∈ range x, d j + ∑ j ∈ range (L - x), d (x + j) := by
    rw [← sum_range_add_sum_Ico _ hx, sum_Ico_eq_sum_range]
  rw [upTo, Nat.shiftRight_eq_div_pow, pow_mul, pack_div hx small]
  simp only [Hint.total, full, land_pow]
  rw [pack_cut hx small, pack_cut le_rfl small, pack_sum (by norm_num) few, pack_sum (by norm_num) (by omega),
    pack_sum (by norm_num) (by omega), parts, Nat.add_sub_cancel]
theorem bands_congr {S S' P P' : ℕ → ℕ} {L : ℕ} (hS : ∀ x ≤ L, S x = S' x) (hP : ∀ x ≤ L, P x = P' x) (ε ε' k x : ℕ)
    (hx : x < L) : bands S P ε ε' k x = bands S' P' ε ε' k x := by
  induction k generalizing x with
  | zero => rw [bands, bands, hS _ hx, hP _ hx]
  | succ k ih => rw [bands, bands, hS _ hx, hP _ hx, hS _ (by omega), ih _ (by omega)]
end Graupel.Luck.Hint
