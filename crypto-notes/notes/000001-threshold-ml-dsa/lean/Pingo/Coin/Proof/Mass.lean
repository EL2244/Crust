import Pingo.Coin.Proof.Bits

/-! # The masses of the digits, of `E_∞` and of the coin -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Classical
open scoped ENNReal
variable {t₀ t₁ : Table}

lemma digits_lt (t₀ t₁ : Table) (b : DigitBits × DigitBits) : digits t₀ t₁ b < 256 := by
  have := (t₁.digit b.2).2
  have := (t₀.digit b.1).2
  unfold digits
  omega

lemma digitsLaw_eq (t₀ t₁ : Table) (x : ℤ) :
    digitsLaw t₀ t₁ x = mean (unif (DigitBits × DigitBits)) fun b => ind ((digits t₀ t₁ b : ℤ) = x) := map_apply_mean ..

lemma digitsLaw_zero (t₀ t₁ : Table) {x : ℤ} (h : x < 0 ∨ 256 ≤ x) : digitsLaw t₀ t₁ x = 0 := by
  rw [digitsLaw_eq, mean_ind_eq_zero]
  intro b _ e
  have := digits_lt t₀ t₁ b
  omega

lemma digitsLaw_apply (h₀ : ∀ c, t₀.th c < 2 ^ 43) (h₁ : ∀ c, t₁.th c < 2 ^ 43) (J₀ J₁ : Fin 16) :
    digitsLaw t₀ t₁ (16 * J₁.val + J₀.val) = t₁.mass J₁ / 2 ^ 47 * (t₀.mass J₀ / 2 ^ 47) := by
  rw [digitsLaw_eq, mean_unif_prod, ← digitMass t₀ h₀, ← digitMass t₁ h₁, map_apply_mean, map_apply_mean, ← mean_mul]
  refine mean_congr _ fun a _ => ?_
  rw [← mean_mul_const]
  refine mean_congr _ fun b _ => ?_
  rw [← ind_and]
  refine ind_congr ?_
  have := (t₀.digit a).2
  have := J₀.2
  simp only [digits, Fin.ext_iff]
  omega

/-- At `e` only the integer `K = ⌊e/256⌋` has mass. -/
lemma continued_eq (t₀ t₁ : Table) (I : Set ℤ) (e : ℤ) : continued t₀ t₁ I e =
    if e / 256 ∈ I then (2 : ℝ≥0∞) ^ (-(e / 256 + 1)) * digitsLaw t₀ t₁ (e % 256) else 0 := by
  unfold continued
  rw [tsum_eq_single (e / 256), show e - 256 * (e / 256) = e % 256 by omega]
  intro K hK
  rw [digitsLaw_zero t₀ t₁ (by omega), mul_zero, ite_self]

lemma coinPart_eq (I : Set ℤ) (e : ℤ) : coinPart I e = if e / 256 ∈ I then coinInf e else 0 := by
  rw [coinInf, coinPart, coinPart, continued_eq, continued_eq, if_pos (Set.mem_univ _)]

lemma low_lt : ∀ c, low.th c < 2 ^ 43 := by decide +kernel
lemma high_lt : ∀ c, high.th c < 2 ^ 43 := by decide +kernel

lemma two_zpow_neg (K : ℕ) : (2 : ℝ≥0∞) ^ (-((K : ℤ) + 1)) = 2⁻¹ ^ (K + 1) := by
  rw [show ((K : ℤ) + 1) = (K + 1 : ℕ) by push_cast; rfl, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]

lemma sum_chain (n : ℕ) (e : ℤ) : ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * digitsLaw low high (e - 256 * K) =
    if 0 ≤ e ∧ e < 256 * n then coinInf e else 0 := by
  split_ifs with h
  · obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (a := e / 256) (by omega)
    rw [sum_eq_single_of_mem K (mem_range.2 (by omega)), coinInf, coinPart, continued_eq, if_pos (Set.mem_univ _), hK,
      two_zpow_neg, show e - 256 * K = e % 256 by omega]
    intro k _ hk
    rw [digitsLaw_zero _ _ (by omega), mul_zero]
  · refine sum_eq_zero fun K hK => ?_
    have := mem_range.1 hK
    rw [digitsLaw_zero _ _ (by omega), mul_zero]

/-- The mean of a function of the coin and the count of ones, over the cases of the chain. -/
lemma mean_coin (n far : ℕ) (g : ℤ → ℕ → ℝ≥0∞) :
    mean (unif (CoinBits n)) (fun b => g (coin n far b) (ones b.2)) =
      ∑ K ∈ range n, 2⁻¹ ^ (K + 1) * mean (digitsLaw low high) (fun x => g (256 * K + x) K) +
        2⁻¹ ^ n * mean (digitsLaw low high) fun x => g (far + x) n := by
  rw [mean_unif_prod, mean_comm]
  refine (mean_ones n fun K => mean (unif (DigitBits × DigitBits)) fun a =>
    g (((if K < n then 256 * K else far) + digits low high a : ℕ) : ℤ) K).trans ?_
  simp only [digitsLaw, mean_map, lt_irrefl, if_false, Nat.cast_add]
  refine congrArg (· + _) (sum_congr rfl fun K hK => ?_)
  simp only [mem_range.1 hK, if_true, Nat.cast_mul, Nat.cast_ofNat]

lemma mean_shift (p : PMF ℤ) (a e : ℤ) : mean p (fun x => ind (a + x = e)) = p (e - a) := by
  rw [← mean_ind_eq]
  exact mean_congr _ fun x _ => ind_congr (by omega)

lemma flagged_true (n far : ℕ) (e : ℤ) : flagged n far (e, true) = if 0 ≤ e ∧ e < 256 * n then coinInf e else 0 := by
  rw [flagged, map_apply_mean, mean_coin n far fun x K => ind ((x, decide (K < n)) = (e, true)), ← sum_chain]
  simp only [Prod.mk.injEq, decide_eq_true_eq, lt_irrefl, and_false, ind_neg not_false, mean_const, mul_zero, add_zero]
  exact sum_congr rfl fun K hK => by simp only [mem_range.1 hK, and_true, mean_shift]

lemma coinLaw_apply (n far : ℕ) (e : ℤ) : coinLaw n far e =
    (if 0 ≤ e ∧ e < 256 * n then coinInf e else 0) + 2⁻¹ ^ n * digitsLaw low high (e - far) := by
  rw [coinLaw, map_apply_mean, mean_coin n far fun x _ => ind (x = e), ← sum_chain]
  simp only [mean_shift]

lemma ones_lt_iff {n far : ℕ} (h : 256 * n ≤ far) (b : CoinBits n) : ones b.2 < n ↔ coin n far b < 256 * n := by
  have := digits_lt low high b.1
  unfold coin
  split_ifs <;> omega

/-- Below `256 n` the coin has the mass of `E_∞`, if far is not below `256 n`. -/
lemma coinLaw_below {n far : ℕ} (h : 256 * n ≤ far) {e : ℤ} (h0 : 0 ≤ e) (h1 : e < 256 * n) :
    coinLaw n far e = coinInf e := by
  rw [coinLaw_apply, if_pos ⟨h0, h1⟩, digitsLaw_zero _ _ (by omega), mul_zero, add_zero]

theorem coinMass : CoinMass := by
  refine ⟨fun I K J₀ J₁ => ?_, fun n far => ⟨flagged_true n far, coinLaw_apply n far, ones_lt_iff⟩⟩
  have := J₀.2
  have := J₁.2
  rw [coinPart, continued_eq, show (256 * K + 16 * J₁.val + J₀.val) / 256 = K by omega,
    show (256 * K + 16 * J₁.val + J₀.val) % 256 = 16 * J₁.val + J₀.val by omega, digitsLaw_apply low_lt high_lt]

end Pingo.Coin.Proof
