import Common.LowBits.Proof.Plan
/-! # No zero divisors

The polynomial `X^256 + 1` is irreducible over `ℚ`. So a nonzero integer polynomial of lower degree is coprime to it, also
over `ℝ`, and multiplication by it is injective modulo `X^256 + 1`. -/
noncomputable section
namespace Common.LowBits
open Classical Finset Polynomial
open scoped BigOperators
variable {n : ℕ} {S : Type}

/-- The polynomial with the coefficients `v`. -/
def poly [Semiring S] (v : Fin n → S) : S[X] := ∑ e, monomial e.val (v e)

theorem coeff_poly [Semiring S] (v : Fin n → S) (e : Fin n) : (poly v).coeff e = v e := by
  rw [poly, finsetSum_coeff, sum_eq_single e]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg fun h => hb (Fin.ext h)]
  · simp
theorem degree_poly [Semiring S] (v : Fin n → S) : (poly v).degree < n := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun e _ => ?_)
  refine (degree_monomial_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.2 e.2
theorem poly_ne_zero [Semiring S] {v : Fin n → S} (h : v ≠ 0) : poly v ≠ 0 := fun h0 =>
  h (funext fun e => by rw [← coeff_poly v e, h0, coeff_zero, Pi.zero_apply])

theorem irreducible_modulus {k : ℕ} (h : n = 2 ^ k) : Irreducible (X ^ n + 1 : ℚ[X]) := by
  have := cyclotomic.irreducible_rat (n := 2 ^ (k + 1)) (by positivity)
  rwa [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm,
    ← h] at this

variable [NeZero n]

theorem not_dvd_poly [Field S] {v : Fin n → S} (hv : v ≠ 0) : ¬ (X ^ n + 1 : S[X]) ∣ poly v := by
  intro h
  have h1 := degree_le_of_dvd h (poly_ne_zero hv)
  rw [← C_1, degree_X_pow_add_C (NeZero.pos n)] at h1
  exact (degree_poly v).not_ge h1

theorem coprime_modulus (hn : Irreducible (X ^ n + 1 : ℚ[X])) {c : Fin n → ℤ} (hc : c ≠ 0) :
    IsCoprime (X ^ n + 1 : ℝ[X]) (poly fun e => (c e : ℝ)) := by
  have h0 : (fun e => (c e : ℚ)) ≠ 0 := fun h => hc (funext fun e => by simpa using congrFun h e)
  have h2 := (hn.coprime_iff_not_dvd.2 (not_dvd_poly h0)).map (mapRingHom (algebraMap ℚ ℝ))
  simpa [poly, Polynomial.map_sum] using h2

/-- The product of polynomials agrees with the negacyclic product modulo `X^n + 1`. -/
theorem dvd_mul_sub (c δ : Fin n → ℝ) : (X ^ n + 1 : ℝ[X]) ∣
    poly c * poly δ - poly fun j => ∑ e, (if e ≤ j then c (j - e) else -c (j - e)) * δ e := by
  have : (poly fun j => ∑ e, (if e ≤ j then c (j - e) else -c (j - e)) * δ e) =
      ∑ e, ∑ k, monomial (k + e).val ((if e ≤ k + e then c k else -c k) * δ e) := by
    simp only [poly, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight e)]
    simp
  rw [this, poly, poly, sum_mul_sum, sum_comm, ← sum_sub_distrib]
  refine dvd_sum fun e _ => ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  rw [monomial_mul_monomial]
  have he := e.2
  have hk := k.2
  by_cases h : k.val + e.val < n
  · have hv : (k + e).val = k.val + e.val := by rw [Fin.val_add, Nat.mod_eq_of_lt h]
    rw [if_pos (Fin.le_def.2 (by omega)), hv, sub_self]
    exact dvd_zero _
  · have hv : (k + e).val + n = k.val + e.val := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg (fun hle => by have := Fin.le_def.1 hle; omega), ← hv]
    refine ⟨monomial (k + e).val (c k * δ e), ?_⟩
    rw [neg_mul, map_neg, sub_neg_eq_add, add_mul, one_mul, mul_comm (X ^ n), monomial_mul_X_pow]

theorem exists_ne_zero (hn : Irreducible (X ^ n + 1 : ℚ[X])) {c : Fin n → ℤ} (hc : c ≠ 0) {δ : Fin n → ℝ}
    (hδ : δ ≠ 0) : ∃ j, ∑ e, (if e ≤ j then (c (j - e) : ℝ) else -(c (j - e) : ℝ)) * δ e ≠ 0 := by
  by_contra h
  push Not at h
  have hd := dvd_mul_sub (fun e => (c e : ℝ)) δ
  simp only [h] at hd
  rw [show (poly fun _ : Fin n => (0 : ℝ)) = 0 by simp [poly], sub_zero] at hd
  exact not_dvd_poly hδ ((coprime_modulus hn hc).dvd_of_dvd_mul_left hd)

theorem noZeroDivisor : NoZeroDivisor := fun _ hc _ hδ =>
  exists_ne_zero (irreducible_modulus (k := 8) (by norm_num)) hc hδ
end Common.LowBits
