import LowerBounds.Looks.Proof.Average
import LowerBounds.Looks.Proof.Dual
import LowerBounds.Looks.Proof.JohnsonForm
/-! # The bound under looks, and the bound for exact sums -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped BigOperators InnerProductSpace

variable {N T : ℕ}

theorem sum_gain_mul (hT : 1 ≤ T) (u : ℕ → Vec N T) (S : Sets N T) (i : Fin N) (c : ℕ → ℝ) :
    (∑ U, dual u U * if i ∉ U.1 then c #(S.1 \ U.1) / #(S.1 \ U.1) else 0) = ∑ t ∈ levels N T, gain u S i t * c t := by
  simp only [gain_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_eq_single_of_mem _ (level_mem hT S U) fun t _ ht => by simp [ht.symm]]
  by_cases h : i ∈ U.1 <;> simp [h]
  ring

theorem pairs_nonempty (hT : 1 ≤ T) (hN : T ≤ N) {t : ℕ} (ht : t ∈ levels N T) : (pairs N T t).Nonempty :=
  card_pos.1 (card_pairs hT hN ht ▸ Nat.mul_pos (Nat.choose_pos (by omega)) (sets_pos ht))

/-- The Cauchy-Schwarz inequality on one level. -/
theorem level_le {ι : Type} {s : Finset ι} (hs : s.Nonempty) {ε v : ι → ℝ} {π : ℝ} (hπ : 0 < π) (hv : 𝔼 p ∈ s, v p ^ 2 ≤ 1 / π)
    (h0 : ∀ p, v p = 0 → ε p = 0) : #s * π * (𝔼 p ∈ s, ε p) ^ 2 ≤ ∑ p ∈ s, ε p ^ 2 / v p ^ 2 := by
  have c : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := ε) (f := fun p => ε p ^ 2 / v p ^ 2) (g := fun p => v p ^ 2)
    (fun _ _ => by positivity) (fun _ _ => sq_nonneg _) fun p _ => by
      by_cases h : v p = 0
      · simp [h0 p h]
      · exact (div_mul_cancel₀ _ (pow_ne_zero 2 h)).ge
  rw [expect_eq_sum_div_card, div_le_div_iff₀ c hπ, one_mul] at hv
  have n : 0 ≤ ∑ p ∈ s, ε p ^ 2 / v p ^ 2 := sum_nonneg fun _ _ => by positivity
  rw [expect_eq_sum_div_card, show #s * π * ((∑ p ∈ s, ε p) / #s) ^ 2 = (∑ p ∈ s, ε p) ^ 2 * π / #s by field_simp, div_le_iff₀ c]
  nlinarith [mul_le_mul_of_nonneg_right h hπ.le, mul_le_mul_of_nonneg_left hv n]

theorem looks_holds : ClaimLooks := fun E _ _ N T X ρ π u S i hρ hπ hK hi hu => by
  have hT := one_le hi
  have hN := le_parties S
  choose ψ ε h1 h2 h3 h4 using X.exists_dual hρ hK
  have key := core X.value ψ (fun S U => h1 U S) hi fun M => (form_le hT hN M · · hu)
  set e : ℕ → ℝ := fun t => 𝔼 p ∈ pairs N T t, ε p.2 p.1 with he
  rw [sum_gain_mul hT u S i fun t => 𝔼 p ∈ pairs N T t, ∑ a ∈ p.1.1, ⟪X.value p.1 a, ψ p.2⟫_ℝ, sum_congr rfl fun t ht => by
    simp only [h2]
    rw [expect_sub_distrib, expect_const (pairs_nonempty hT hN ht)]] at key
  have n : (0 : ℝ) < N.choose (T - 1) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have : Nonempty (Sets N (T - 1)) := Fintype.card_pos_iff.1 (by rw [card_sets]; exact_mod_cast n)
  have all : ∑ t ∈ levels N T, ρ ^ 2 * sets N T t * π t * e t ^ 2 ≤ 𝔼 U, ρ ^ 2 * ∑ S, ε U S ^ 2 / ‖X.noise S U‖ ^ 2 := by
    rw [← mul_expect, Fintype.expect_eq_sum_div_card, card_sets, ← Fintype.sum_prod_type_right',
      ← sum_fiberwise_of_maps_to (t := levels N T) (g := fun p : Sets N T × Sets N (T - 1) => #(p.1.1 \ p.2.1))
        fun p _ => level_mem hT p.1 p.2, sum_div, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have := level_le (pairs_nonempty hT hN ht) (ε := fun p => ε p.2 p.1) (hπ t ht).1 (hπ t ht).2 fun p => h3 p.2 p.1
    rw [card_pairs hT hN ht, Nat.cast_mul] at this
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ n).2 (le_trans (le_of_eq ?_) this)) (sq_nonneg _)
    ring
  have one : ρ ^ 2 * 𝔼 U, ‖ψ U‖ ^ 2 + 𝔼 U, ρ ^ 2 * ∑ S, ε U S ^ 2 / ‖X.noise S U‖ ^ 2 ≤ 1 := by
    rw [mul_expect, ← expect_add_distrib]
    exact expect_le univ_nonempty fun U _ => by rw [← mul_add]; exact h4 U
  have m0 : 0 ≤ X.mean := expect_nonneg fun _ _ => sq_nonneg _
  have := last (g := gain u S i) (e := e) (Λ := fun t => ρ ^ 2 * sets N T t * π t) (V := X.mean / ρ ^ 2)
    (p := ρ ^ 2 * 𝔼 U, ‖ψ U‖ ^ 2) (fun t ht => mul_pos (mul_pos (by positivity) (Nat.cast_pos.2 (sets_pos ht))) (hπ t ht).1)
    (by positivity) (mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)) (by linarith)
    (key.trans_eq (by rw [Sharing.mean]; field_simp))
  rwa [le_div_iff₀' (by positivity)] at this

theorem exact_of (hb : ClaimBest) : ClaimExact := fun E _ _ N T X S i hi h => by
  have hT := one_le hi
  have hN := le_parties S
  obtain ⟨hu, hA, -⟩ := hb N T S S i i hi hi
  choose ψ σ h1 h2 h3 h4 using fun U => X.exists_unit U fun S => h S U
  have key := core X.value ψ (fun S U => h1 U S) hi fun M => (form_le hT hN M · · hu)
  have : Nonempty (Sets N (T - 1)) := Fintype.card_pos_iff.1 (by rw [card_sets]; exact Nat.choose_pos (by omega))
  have lev : ∀ t ∈ levels N T, 𝔼 p ∈ pairs N T t, σ p.2 = 𝔼 U, σ U := fun t ht => by
    have : (sets N T t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sets_pos ht).ne'
    rw [expect_eq_sum_div_card, card_pairs hT hN ht, Fintype.expect_eq_sum_div_card, card_sets, pairs, sum_filter,
      Fintype.sum_prod_type_right]
    simp only [← sum_filter, sum_const, card_level hT hN _ ht, nsmul_eq_mul, ← mul_sum, Nat.cast_mul]
    field_simp
  rw [sum_gain_mul hT _ S i fun t => 𝔼 p ∈ pairs N T t, ∑ a ∈ p.1.1, ⟪X.value p.1 a, ψ p.2⟫_ℝ, sum_congr rfl fun t ht => by
    simp only [h2]
    rw [lev t ht], ← sum_mul, mul_pow, hA] at key
  have f0 : 0 ≤ factor S i := hA ▸ sq_nonneg _
  have m0 : 0 ≤ X.mean := expect_nonneg fun _ _ => sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ _ => Metric.infDist_nonneg)
    (expect_le_expect fun U _ => h3 U) 2) f0) (key.trans ?_)
  exact mul_le_of_le_one_right m0 (expect_le univ_nonempty fun U _ => h4 U)

end LowerBounds.Looks
