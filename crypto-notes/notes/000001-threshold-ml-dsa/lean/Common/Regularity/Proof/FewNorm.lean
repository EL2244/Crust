import Common.Regularity.Proof.Ring

/-! # A short integer vector cannot vanish at many roots of U^d + 1 modulo q

The matrix of multiplication by a in Z[U]/(U^d + 1) has the values of a at the roots as eigenvalues. Over the complex
numbers none of them is zero, when 2d is a power of two. Modulo q, each root at which a vanishes gives a factor q of the
determinant. The determinant is at most d! times the d-th power of the largest entry. -/

noncomputable section
namespace Common.Regularity.Few
open Classical Finset Matrix Polynomial

variable {d : ℕ} [NeZero d] {R : Type} [CommRing R]

/-- The matrix of multiplication by a modulo U^d + 1. -/
def times (a : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ := of fun u v => if v ≤ u then a (u - v) else -a (u - v)
def value (a : Fin d → ℤ) (x : R) : R := ∑ j, (a j : R) * x ^ (j : ℕ)

omit [NeZero d] in
theorem shift {x : R} (hx : x ^ d = -1) (y : R) (m v : Fin d) :
    x ^ ((m + v : Fin d) : ℕ) * (if v ≤ m + v then y else -y) = y * x ^ (m : ℕ) * x ^ (v : ℕ) := by
  have hm := m.isLt
  have hv := v.isLt
  have e := Fin.val_add_eq_ite m v
  rw [mul_assoc, ← pow_add]
  split_ifs at e with h
  · have h1 : ((m + v : Fin d) : ℕ) + d = m + v := by omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring
  · rw [if_pos (by rw [Fin.le_def]; omega), e, mul_comm]

theorem row_times {x : R} (hx : x ^ d = -1) (a : Fin d → ℤ) (v : Fin d) :
    ∑ u : Fin d, x ^ (u : ℕ) * (times a u v : R) = value a x * x ^ (v : ℕ) := by
  rw [value, sum_mul, ← Equiv.sum_comp (Equiv.addRight v)]
  refine sum_congr rfl fun m _ => ?_
  rw [← shift hx]
  simp only [Equiv.coe_addRight, times, of_apply, add_sub_cancel_right]
  split_ifs <;> simp

theorem vander_times {w : Fin d → R} (hw : ∀ k, w k ^ d = -1) (a : Fin d → ℤ) :
    vandermonde w * (times a).map (Int.castRingHom R) = diagonal (fun k => value a (w k)) * vandermonde w := by
  ext k v
  rw [diagonal_mul, mul_apply]
  exact row_times (hw k) a v

theorem root_pow {F : Type} [CommRing F] [IsDomain F] {z : F} (hz : IsPrimitiveRoot z (2 * d)) (k : ℕ) :
    (z ^ (2 * k + 1)) ^ d = -1 := by
  have h : z ^ d = -1 := (hz.pow (by have := NeZero.pos d; omega) (mul_comm 2 d)).eq_neg_one_of_two_right
  rw [← pow_mul, mul_comm, pow_mul, h]
  exact Odd.neg_one_pow ⟨k, rfl⟩

omit [NeZero d] in
theorem root_inj {F : Type} [CommRing F] {z : F} (hz : IsPrimitiveRoot z (2 * d)) :
    Function.Injective fun k : Fin d => z ^ (2 * (k : ℕ) + 1) := fun i j h =>
  Fin.ext (by have := hz.pow_inj (i := 2 * i + 1) (j := 2 * j + 1) (by omega) (by omega) h; omega)

omit [NeZero d] in
theorem value_ne_zero {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) (ht : n.totient = d) {a : Fin d → ℤ}
    (ha : a ≠ 0) : value a z ≠ 0 := by
  intro h
  let p : ℚ[X] := ∑ j : Fin d, C (a j : ℚ) * X ^ (j : ℕ)
  have hp : p ≠ 0 := fun e => ha (funext fun j => by
    have := congrArg (coeff · j) e
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, if_true, coeff_zero, Int.cast_eq_zero] at this
    exact this)
  have h0 : aeval z p = 0 := by
    rw [← h]
    simp [p, value]
  have h1 := (minpoly.degree_le_of_ne_zero ℚ z hp h0).trans_lt (degree_sum_fin_lt _)
  rw [← cyclotomic_eq_minpoly_rat hz hn, degree_cyclotomic, ht] at h1
  exact lt_irrefl _ h1

theorem det_ne_zero (ht : (2 * d).totient = d) (hc : ∀ k < d, (2 * k + 1).Coprime (2 * d)) {a : Fin d → ℤ}
    (ha : a ≠ 0) : (times a).det ≠ 0 := by
  have h0 : 0 < 2 * d := by have := NeZero.pos d; omega
  have hz := Complex.isPrimitiveRoot_exp (2 * d) h0.ne'
  have e := congrArg det (vander_times (fun k : Fin d => root_pow hz k) a)
  intro h
  rw [det_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero, mul_zero, det_diagonal] at e
  refine mul_ne_zero (prod_ne_zero_iff.2 fun k _ => ?_) (det_vandermonde_ne_zero_iff.2 (root_inj hz)) e.symm
  exact value_ne_zero h0 (hz.pow_of_coprime _ (hc k k.isLt)) ht ha

theorem pow_dvd_det {p : ℕ} [hp : Fact p.Prime] {w : Fin d → ZMod p} (hw : ∀ k, w k ^ d = -1)
    (hi : Function.Injective w) (a : Fin d → ℤ) (S : Finset (Fin d)) (hS : ∀ k ∈ S, value a (w k) = 0) :
    (p : ℤ) ^ #S ∣ (times a).det := by
  let V : Matrix (Fin d) (Fin d) ℤ := vandermonde fun k => ((w k).val : ℤ)
  have hV : V.map (Int.castRingHom (ZMod p)) = vandermonde w := by
    ext k j; simp [V]
  have rows : ∀ k ∈ S, ∀ v, (p : ℤ) ∣ (V * times a) k v := fun k hk v => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun (congrFun (vander_times hw a) k) v
    rw [← hV, ← Matrix.map_mul, diagonal_mul, hS k hk, zero_mul] at this
    exact this
  let W : Matrix (Fin d) (Fin d) ℤ := of fun k v => if k ∈ S then (V * times a) k v / p else (V * times a) k v
  have split : V * times a = diagonal (fun k => if k ∈ S then (p : ℤ) else 1) * W := by
    ext k v
    rw [diagonal_mul]
    simp only [W, of_apply]
    split_ifs with hk
    · exact (Int.mul_ediv_cancel' (rows k hk v)).symm
    · exact (one_mul _).symm
  have e := congrArg det split
  rw [det_mul, det_mul, det_diagonal, prod_ite_mem, univ_inter, prod_const] at e
  have nd : ¬ (p : ℤ) ∣ V.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)), RingHom.map_det,
      RingHom.mapMatrix_apply, hV]
    exact det_vandermonde_ne_zero_iff.2 hi
  have co : IsCoprime (p : ℤ) V.det := (Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd.2 nd
  exact co.pow_left.dvd_of_dvd_mul_left ⟨_, e⟩

/-- A nonzero vector that vanishes at n roots modulo p has an entry above B, if d! B^d is under p^n. -/
theorem large_entry (ht : (2 * d).totient = d) (hc : ∀ k < d, (2 * k + 1).Coprime (2 * d)) {p : ℕ} [Fact p.Prime]
    {w : Fin d → ZMod p} (hw : ∀ k, w k ^ d = -1) (hi : Function.Injective w) {a : Fin d → ℤ} (ha : a ≠ 0)
    {S : Finset (Fin d)} (hS : ∀ k ∈ S, value a (w k) = 0) {n B : ℕ} (hn : n ≤ #S)
    (hB : d.factorial * B ^ d < p ^ n) : ∃ j, B < (a j).natAbs := by
  by_contra h
  have small : ∀ j, |a j| ≤ B := fun j => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast not_lt.1 (not_exists.1 h j)
  have up := det_le (A := times a) (abv := AbsoluteValue.abs) (x := (B : ℤ)) fun u v => by
    simp only [times, of_apply, AbsoluteValue.abs_apply]
    split_ifs
    · exact small _
    · rw [abs_neg]; exact small _
  have low := Int.le_of_dvd (abs_pos.2 (det_ne_zero ht hc ha))
    ((dvd_abs _ _).2 ((pow_dvd_pow _ hn).trans (pow_dvd_det hw hi a S hS)))
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at up
  have := low.trans up
  exact absurd hB (not_lt.2 (by exact_mod_cast this))

end Common.Regularity.Few
