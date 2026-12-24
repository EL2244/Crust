import Mathlib
/-! Short elements are units, for the concrete parameters: R = Z[X]/(X^64+1), p = 332^32+1. -/
namespace NegacyclicUnits
open Finset Matrix

def p : ℕ := 474699395344043537889124754459764136630853479414268229225205660257201282430795777
theorem p_eq : p = 332 ^ 32 + 1 := by norm_num [p]

theorem p_prime : p.Prime := by
  unfold p
  refine lucas_primality _ (3 : ZMod 474699395344043537889124754459764136630853479414268229225205660257201282430795777) (by reduce_mod_char) ?_
  intro q hq hd
  have e : 474699395344043537889124754459764136630853479414268229225205660257201282430795777 - 1 = 2 ^ 64 * 83 ^ 32 := by norm_num
  rw [e] at hd
  rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    subst this
    reduce_mod_char; decide +kernel
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)).mp (hq.dvd_of_dvd_pow h)
    subst this
    reduce_mod_char; decide +kernel

/-- Hadamard -/
theorem hadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ j, ∑ i, M i j ^ 2 := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let o := b.toBasis.orientation
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => M i j)
  have h1 := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v, Module.Basis.det_apply] at h1
  have e : b.toBasis.toMatrix v = M := by
    ext i j; simp [Module.Basis.toMatrix_apply, b, v]
  rw [e] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, ← Finset.prod_pow] at h2
  refine h2.trans (le_of_eq (prod_congr rfl fun j _ => ?_))
  rw [EuclideanSpace.norm_sq_eq]; simp [v]

/-- image of x in any ring, X ↦ β -/
def ev {S : Type*} [CommRing S] (β : S) (x : Fin 64 → ℤ) : S := ∑ i, (x i : S) * β ^ (i : ℕ)

/-- negacyclic matrix of multiplication by x -/
def neg (x : Fin 64 → ℤ) : Matrix (Fin 64) (Fin 64) ℤ :=
  fun i j => (if j ≤ i then 1 else -1) * x (i - j)

lemma col {S : Type*} [CommRing S] (β : S) (hβ : β ^ 64 = -1) (x : Fin 64 → ℤ) (j : Fin 64) :
    ∑ i : Fin 64, β ^ (i : ℕ) * (neg x i j : S) = β ^ (j : ℕ) * ev β x := by
  rw [ev, ← Equiv.sum_comp (Equiv.subRight j) (fun i => (x i : S) * β ^ (i : ℕ)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [neg, Equiv.subRight_apply]
  split_ifs with h
  · have : (i : ℕ) = j + ((i - j : Fin 64) : ℕ) := by
      rw [Fin.sub_val_of_le h]; have := Fin.le_def.mp h; omega
    have e : β ^ (i : ℕ) = β ^ (j : ℕ) * β ^ ((i - j : Fin 64) : ℕ) := by rw [← pow_add, ← this]
    rw [e]; push_cast; ring
  · have : 64 + (i : ℕ) = j + ((i - j : Fin 64) : ℕ) := by
      have := Fin.lt_def.mp (not_le.mp h)
      rw [Fin.val_sub]; omega
    have e : β ^ 64 * β ^ (i : ℕ) = β ^ (j : ℕ) * β ^ ((i - j : Fin 64) : ℕ) := by
      rw [← pow_add, ← pow_add, this]
    rw [hβ] at e
    push_cast; linear_combination (x (i - j) : S) * e

lemma ev_mulVec {S : Type*} [CommRing S] (β : S) (hβ : β ^ 64 = -1) (x y : Fin 64 → ℤ) :
    ev β (neg x *ᵥ y) = ev β x * ev β y := by
  have : ev β x * ev β y = ∑ j, (∑ i : Fin 64, β ^ (i : ℕ) * (neg x i j : S)) * (y j : S) := by
    simp only [col β hβ]
    conv_lhs => rw [ev.eq_1 β y]
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this, ev]
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- x divides its norm -/
lemma ev_dvd {S : Type*} [CommRing S] (β : S) (hβ : β ^ 64 = -1) (x : Fin 64 → ℤ) :
    ev β x ∣ ((neg x).det : S) := by
  refine ⟨ev β ((neg x).adjugate *ᵥ Pi.single 0 1), ?_⟩
  rw [← ev_mulVec β hβ, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ev,
    sum_eq_single 0]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma ev_ne (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 128) (x : Fin 64 → ℤ) (hx : x ≠ 0) : ev ζ x ≠ 0 := by
  intro h
  have li := linearIndependent_pow (K := ℚ) ζ
  have hd : (minpoly ℚ ζ).natDegree = 64 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num), Polynomial.natDegree_cyclotomic]
    have : (128 : ℕ) = 2 ^ (6 + 1) := by norm_num
    rw [this, Nat.totient_prime_pow_succ Nat.prime_two]; norm_num
  rw [hd] at li
  have := Fintype.linearIndependent_iff.mp li (fun i => (x i : ℚ)) (by
    rw [← h, ev]; exact sum_congr rfl fun i _ => by rw [Algebra.smul_def]; simp)
  apply hx; funext i; exact_mod_cast this i

theorem det_ne (x : Fin 64 → ℤ) (hx : x ≠ 0) : (neg x).det ≠ 0 := by
  intro h
  obtain ⟨y, hy, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hζ := Complex.isPrimitiveRoot_exp 128 (by norm_num)
  have h64 : Complex.exp (2 * Real.pi * Complex.I / (128 : ℕ)) ^ 64 = -1 :=
    (hζ.pow (by norm_num) (show 128 = 64 * 2 by norm_num)).eq_neg_one_of_two_right
  have := ev_mulVec _ h64 x y
  rw [h0] at this
  exact mul_ne_zero (ev_ne _ hζ x hx) (ev_ne _ hζ y hy) (by rw [← this]; simp [ev])

/-- |N(x)|^2 ≤ (|x|_2^2)^64 -/
theorem det_le (x : Fin 64 → ℤ) : (neg x).det ^ 2 ≤ (∑ i, x i ^ 2) ^ 64 := by
  have h := hadamard ((neg x).map (Int.cast : ℤ → ℝ))
  have e : ∀ j, ∑ i, neg x i j ^ 2 = ∑ i, x i ^ 2 := fun j => by
    rw [← Equiv.sum_comp (Equiv.subRight j) (fun i => x i ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    simp only [neg, Equiv.subRight_apply]; split_ifs <;> ring
  rw [← Int.cast_det] at h
  have h' : (neg x).det ^ 2 ≤ ∏ j, ∑ i, neg x i j ^ 2 := by
    simp only [map_apply] at h; exact_mod_cast h
  simpa only [e, prod_const, card_univ, Fintype.card_fin] using h'

/-- In ANY commutative ring S with β^2 = 332, β^64 = -1 (e.g. R/(X^2 - 332), β the class of X), a
nonzero x with |x|^2 ≤ 332 maps to a unit. -/
theorem short_unit {S : Type*} [CommRing S] (β : S) (h2 : β ^ 2 = 332) (hβ : β ^ 64 = -1)
    (x : Fin 64 → ℤ) (hx : x ≠ 0) (hn : ∑ i, x i ^ 2 ≤ 332) : IsUnit (ev β x) := by
  have hp : ((p : ℤ) : S) = 0 := by
    have : β ^ 64 = (β ^ 2) ^ 32 := by rw [← pow_mul]
    rw [p_eq, Nat.cast_add, Nat.cast_pow, Int.cast_add, Int.cast_pow]
    simp only [Nat.cast_ofNat, Int.cast_ofNat, Nat.cast_one, Int.cast_one]
    rw [← h2, ← this, hβ, neg_add_cancel]
  have hlt : |(neg x).det| < p := by
    have h1 := (det_le x).trans (pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) hn 64)
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    refine lt_of_le_of_lt h1 ?_
    norm_num [p]
  have hnd : ¬ (p : ℤ) ∣ (neg x).det := fun h => det_ne x hx (Int.eq_zero_of_abs_lt_dvd h hlt)
  have hc : IsCoprime (p : ℤ) (neg x).det :=
    (Nat.prime_iff_prime_int.mp p_prime).irreducible.coprime_iff_not_dvd.mpr hnd
  obtain ⟨a, b, hab⟩ := hc
  have := congrArg (Int.cast : ℤ → S) hab
  rw [Int.cast_add, Int.cast_mul, hp, mul_zero, zero_add, Int.cast_mul, Int.cast_one] at this
  exact isUnit_of_dvd_unit (ev_dvd β hβ x) (IsUnit.of_mul_eq_one_right _ this)

/-- differences of distinct challenges with |c|^2 ≤ 82 (30 x ±1, 13 x ±2) are units in S (e.g. R/(X^2 - 332)) -/
theorem challenge_diff_unit {S : Type*} [CommRing S] (β : S) (h2 : β ^ 2 = 332) (hβ : β ^ 64 = -1)
    (c c' : Fin 64 → ℤ) (hne : c ≠ c') (hc : ∑ i, c i ^ 2 ≤ 82) (hc' : ∑ i, c' i ^ 2 ≤ 82) :
    IsUnit (ev β c - ev β c') := by
  have : ev β c - ev β c' = ev β (c - c') := by
    simp only [ev, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp [sub_mul]
  rw [this]
  refine short_unit β h2 hβ _ (sub_ne_zero.mpr hne) ?_
  have : ∑ i, (c - c') i ^ 2 ≤ ∑ i, (2 * c i ^ 2 + 2 * c' i ^ 2) :=
    sum_le_sum fun i _ => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (c i + c' i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith

lemma abs_neg_entry (c : Fin 64 → ℤ) (i j : Fin 64) : |neg c i j| = |c (i - j)| := by
  simp only [neg]; split_ifs <;> simp

lemma row_l1 (c : Fin 64 → ℤ) (i : Fin 64) : ∑ j, |neg c i j| = ∑ k, |c k| := by
  simp only [abs_neg_entry]; exact Equiv.sum_comp (Equiv.subLeft i) (fun k => |c k|)

lemma col_l1 (c : Fin 64 → ℤ) (j : Fin 64) : ∑ i, |neg c i j| = ∑ k, |c k| := by
  simp only [abs_neg_entry]; exact Equiv.sum_comp (Equiv.subRight j) (fun k => |c k|)

/-- T ≤ |c|_1 in l2 (one ring element; neg c *ᵥ y is the product c y by ev_mulVec) -/
theorem op_l2 (c y : Fin 64 → ℤ) :
    ∑ i, (neg c *ᵥ y) i ^ 2 ≤ (∑ k, |c k|) ^ 2 * ∑ j, y j ^ 2 := by
  have h : ∀ i, (neg c *ᵥ y) i ^ 2 ≤ (∑ k, |c k|) * ∑ j, |neg c i j| * y j ^ 2 := fun i => by
    rw [← row_l1 c i]
    show (∑ j, neg c i j * y j) ^ 2 ≤ _
    exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun j _ => abs_nonneg _)
      (fun j _ => by positivity) (fun j _ => by rw [← mul_assoc, abs_mul_abs_self]; ring)
  refine (sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp only [← sum_mul, col_l1]
  rw [← mul_sum]; ring

end NegacyclicUnits
#print axioms NegacyclicUnits.p_prime
#print axioms NegacyclicUnits.hadamard
#print axioms NegacyclicUnits.det_ne
#print axioms NegacyclicUnits.det_le
#print axioms NegacyclicUnits.short_unit
#print axioms NegacyclicUnits.challenge_diff_unit
#print axioms NegacyclicUnits.ev_mulVec
#print axioms NegacyclicUnits.op_l2
