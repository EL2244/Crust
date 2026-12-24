import Ml87.Glaze.Common.Tools.Mean
import Ml87.Pingo.Proof.Base.Coin.CoinSpec
-- A copy of `Pingo.Coin.Proof.Bits`, cut to what is used here.
/-! # Leading ones, the first zero and the digits -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Classical
open scoped ENNReal
variable {n : ℕ}

lemma map_apply_mean {α β : Type} (p : PMF α) (f : α → β) (b : β) : p.map f b = mean p fun a => ind (f a = b) := by
  rw [← mean_ind_eq, mean_map]

lemma mean_bits_succ (g : (Fin (n + 1) → Bool) → ℝ≥0∞) :
    mean (unif (Fin (n + 1) → Bool)) g = 2⁻¹ * mean (unif (Fin n → Bool)) (fun r => g (Fin.cons true r)) +
      2⁻¹ * mean (unif (Fin n → Bool)) fun r => g (Fin.cons false r) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ : Fin (n + 1) => Bool), mean_unif_prod, mean_unif, Fintype.sum_bool,
    Fintype.card_bool, ENNReal.div_eq_inv_mul, mul_add]
  rfl

@[simp] lemma ones_cons_true (r : Fin n → Bool) : ones (Fin.cons true r : Fin (n + 1) → Bool) = ones r + 1 := by
  simp [ones]

@[simp] lemma ones_cons_false (r : Fin n → Bool) : ones (Fin.cons false r : Fin (n + 1) → Bool) = 0 := by
  simp [ones]

/-- The mean of a function of the count of leading ones. -/
lemma mean_ones : ∀ (n : ℕ) (g : ℕ → ℝ≥0∞), mean (unif (Fin n → Bool)) (fun r => g (ones r)) =
    ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * g K + 2⁻¹ ^ n * g n
  | 0, g => by simp [ones]
  | n + 1, g => by
    rw [mean_bits_succ]
    simp only [ones_cons_true, ones_cons_false, mean_const]
    rw [mean_ones n fun K => g (K + 1), sum_range_succ', mul_add, mul_sum]
    simp only [pow_succ' _ (_ + 1), mul_assoc, pow_succ' (2⁻¹ : ℝ≥0∞) n, zero_add, pow_one]
    ring

lemma two_mul_inv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The bits of a number, each with the chance that the first zero stands at its place. -/
lemma sum_bits (th : ℕ) : ∀ n : ℕ,
    (2 : ℝ≥0∞) ^ n * ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * ind (th.testBit (n - 1 - K) = true) = (th % 2 ^ n : ℕ)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    have e : ∀ K, n + 1 - 1 - (K + 1) = n - 1 - K := fun K => by omega
    have b : ind (th.testBit n = true) = (th / 2 ^ n % 2 : ℕ) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (th / 2 ^ n) with h | h <;> simp [h, ind]
    rw [sum_range_succ', Nat.mod_pow_succ]
    simp only [e, pow_succ' (2⁻¹ : ℝ≥0∞) (_ + 1), mul_assoc]
    rw [← mul_sum, Nat.add_sub_cancel, Nat.sub_zero, b, Nat.cast_add, ← sum_bits th n]
    push_cast
    calc _ = (2 * 2⁻¹) * ((2 : ℝ≥0∞) ^ n * ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * ind (th.testBit (n - 1 - K) = true)) +
          (2 * 2⁻¹) * (2 ^ n * (th / 2 ^ n % 2 : ℕ)) := by ring
      _ = _ := by rw [two_mul_inv, one_mul, one_mul]

theorem firstZero : FirstZero := fun n th h => by
  rw [map_apply_mean]
  have e := mean_ones n fun K => ind ((decide (K < n) && th.testBit (n - 1 - K)) = true)
  refine e.trans ?_
  rw [ind_neg (by simp), mul_zero, add_zero, ENNReal.eq_div_iff (by simp) (by simp)]
  have := sum_bits th n
  rw [Nat.mod_eq_of_lt h] at this
  rw [← this]
  congr 1
  exact sum_congr rfl fun K hK => by simp [mem_range.1 hK]

lemma mean_keeps {th : ℕ} (h : th < 2 ^ n) (g : Bool → ℝ≥0∞) :
    mean (unif (Fin n → Bool)) (fun r => g (keeps th r)) = th / 2 ^ n * g true + (2 ^ n - th : ℕ) / 2 ^ n * g false := by
  have p : mean (unif (Fin n → Bool)) (fun r => ind (keeps th r = true)) = th / 2 ^ n := by
    rw [← map_apply_mean, firstZero n th h]
  have q : mean (unif (Fin n → Bool)) (fun r => ind (¬ keeps th r = true)) = (2 ^ n - th : ℕ) / 2 ^ n := by
    have s := mean_ind_add_not (unif (Fin n → Bool)) fun r => keeps th r = true
    have t : (th : ℝ≥0∞) / 2 ^ n + (2 ^ n - th : ℕ) / 2 ^ n = 1 := by
      rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_cancel' h.le]
      push_cast
      exact ENNReal.div_self (by simp) (by simp)
    rw [p, ← t] at s
    exact (ENNReal.add_right_inj (ENNReal.div_ne_top (by simp) (by simp))).1 s
  rw [← p, ← q, ← mean_mul_const, ← mean_mul_const, ← mean_add]
  refine mean_congr _ fun r _ => ?_
  cases keeps th r <;> simp [ind]

lemma cell_bijective : Function.Bijective cell := by decide +kernel

theorem digitMass : DigitMass := fun t ht J => by
  rw [map_apply_mean, mean_unif_prod]
  have inner : ∀ c : Fin 4 → Bool, mean (unif (Fin 43 → Bool)) (fun r => ind (t.digit (c, r) = J)) =
      (fun c' : Fin 16 => (t.th c' : ℝ≥0∞) / 2 ^ 43 * ind (c' = J) + (2 ^ 43 - t.th c' : ℕ) / 2 ^ 43 * ind (t.al c' = J))
        (Equiv.ofBijective cell cell_bijective c) := fun c =>
    mean_keeps (ht (cell c)) fun k => ind ((if k then cell c else t.al (cell c)) = J)
  simp only [inner]
  rw [mean_unif_congr (Equiv.ofBijective cell cell_bijective) fun c' : Fin 16 =>
    (t.th c' : ℝ≥0∞) / 2 ^ 43 * ind (c' = J) + (2 ^ 43 - t.th c' : ℕ) / 2 ^ 43 * ind (t.al c' = J), mean_unif,
    sum_add_distrib]
  simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, Table.mass, sum_filter, Nat.cast_add,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Fintype.card_fin]
  have two : ((16 : ℕ) : ℝ≥0∞)⁻¹ * (2 ^ 43)⁻¹ = (2 ^ 47)⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  simp only [ENNReal.div_eq_inv_mul, ← two, mul_assoc, mul_add, mul_sum, mul_ite, mul_zero]

end Pingo.Coin.Proof
