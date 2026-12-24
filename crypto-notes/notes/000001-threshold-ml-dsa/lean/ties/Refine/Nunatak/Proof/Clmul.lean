import Refine.Nunatak.Field
/-! # Carry-less products from integer products of words with holes -/
namespace Refine.Nunatak.Gf
open Polynomial Aggregate.Circuit Finset

variable {R : Type} [CommRing R] [CharP R 2] (x : R)

theorem ev_add_mul {a k : ℕ} (h : a < 2 ^ k) (b : ℕ) : ev x (a + 2 ^ k * b) = ev x a + x ^ k * ev x b := by
  have : a + 2 ^ k * b = a ^^^ (b <<< k) := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [add_comm, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_xor, Nat.testBit_shiftLeft]
    split_ifs with h1
    · simp [show ¬ k ≤ j by omega]
    · simp [show k ≤ j by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h1)))]
  rw [this, ev_xor, ev_shiftLeft]
theorem ev_split (n k : ℕ) : ev x n = ev x (n % 2 ^ k) + x ^ k * ev x (n / 2 ^ k) := by
  rw [← ev_add_mul x (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.mod_add_div]
omit [CharP R 2] in
theorem ev_pow_mul (e n : ℕ) : ev x (2 ^ e * n) = x ^ e * ev x n := by
  rw [← ev_shiftLeft, Nat.shiftLeft_eq, mul_comm]
theorem ev_mod_two (c : ℕ) : ev x (c % 2) = c := by
  rw [← CharP.cast_eq_mod R 2 c |>.symm]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

/-- The number with the digits c in base 32. -/
def base32 (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ u ∈ range n, c u * 32 ^ u
theorem base32_bits (c : ℕ → ℕ) (n : ℕ) (hc : ∀ u < n, c u < 32) : base32 c n < 2 ^ (5 * n) ∧
    ∀ p, (base32 c n).testBit p = (decide (p / 5 < n) && (c (p / 5)).testBit (p % 5)) := by
  induction n with
  | zero => simp [base32]
  | succ n ih =>
    have ih := ih fun u hu => hc u (by omega)
    have h := hc n (by omega)
    have e : base32 c (n + 1) = 2 ^ (5 * n) * c n + base32 c n := by
      rw [base32, sum_range_succ, pow_mul, add_comm, mul_comm]; rfl
    refine ⟨?_, fun p => ?_⟩
    · have := ih.1
      rw [e, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
      nlinarith [Nat.two_pow_pos (5 * n)]
    · rw [e, Nat.testBit_two_pow_mul_add _ ih.1]
      split_ifs with h1
      · rw [ih.2]; simp [show p / 5 < n by omega, show p / 5 < n + 1 by omega]
      · by_cases h2 : p / 5 = n
        · simp [h2, show p - 5 * n = p % 5 by omega]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (show 32 ≤ 2 ^ (p - 5 * n) from
            Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ p - 5 * n by omega)))]
          simp [show ¬ p / 5 < n + 1 by omega]
theorem ev_base32 (c : ℕ → ℕ) (n : ℕ) (hc : ∀ u < n, c u < 32) :
    ev x (base32 c n) = ∑ u ∈ range n, ev x (c u) * (x ^ 5) ^ u := by
  induction n with
  | zero => simp [base32]
  | succ n ih =>
    have h := (base32_bits c n fun u hu => hc u (by omega)).1
    have e : base32 c (n + 1) = base32 c n + 2 ^ (5 * n) * c n := by
      rw [base32, sum_range_succ, pow_mul, mul_comm]; rfl
    rw [e, ev_add_mul x h, ih fun u hu => hc u (by omega), sum_range_succ, pow_mul, mul_comm]

/-- The bits of h are the places below n that are r modulo 5. -/
def Holes (n r h : ℕ) : Prop := ∀ p, h.testBit p = decide (p < n ∧ p % 5 = r)
theorem holes_of (n r h : ℕ) (h1 : h < 2 ^ n) (h2 : ∀ p < n, h.testBit p = decide (p % 5 = r)) : Holes n r h := fun p => by
  by_cases hp : p < n
  · simp [h2 p hp, hp]
  · simp [hp, Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hp)))]

/-- The bits of a at the places i + 5 s, as a polynomial. -/
noncomputable def part (a i : ℕ) : ℕ[X] := ∑ s ∈ range 13, monomial s (if a.testBit (i + 5 * s) then 1 else 0)
theorem part_coeff (a i s : ℕ) : (part a i).coeff s = if s < 13 ∧ a.testBit (i + 5 * s) then 1 else 0 := by
  simp only [part, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  by_cases h : s < 13 <;> simp [h]
theorem part_le (a i s : ℕ) : (part a i).coeff s ≤ 1 := by rw [part_coeff]; split_ifs <;> omega
theorem part_natDegree (a i : ℕ) : (part a i).natDegree < 13 :=
  Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun s hs => by rw [part_coeff, if_neg (by omega)])
theorem and_holes {a i h : ℕ} (ha : a < 2 ^ 64) (hi : i < 5) (hh : Holes 64 i h) :
    a &&& h = 2 ^ i * base32 (part a i).coeff 13 := by
  refine Nat.eq_of_testBit_eq fun p => ?_
  rw [Nat.testBit_and, hh, Nat.testBit_two_pow_mul,
    (base32_bits _ 13 fun u _ => lt_of_le_of_lt (part_le a i u) (by norm_num)).2, part_coeff]
  by_cases h1 : i ≤ p ∧ (p - i) % 5 = 0
  · have e : i + 5 * ((p - i) / 5) = p := by omega
    rw [e, h1.2]
    by_cases h2 : p < 64
    · by_cases h3 : a.testBit p <;> simp [h1.1, h2, h3, show p % 5 = i by omega, show (p - i) / 5 < 13 by omega]
    · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h2)))]
  · have h3 : ¬ (p < 64 ∧ p % 5 = i) := by omega
    by_cases h2 : i ≤ p
    · have : Nat.testBit 1 ((p - i) % 5) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      split_ifs <;> simp [h3, this]
    · simp [h3, h2]
theorem conv {S : Type} [CommSemiring S] (z : S) (P Q : ℕ[X]) (hP : P.natDegree < 13) (hQ : Q.natDegree < 13) :
    (∑ s ∈ range 13, (P.coeff s : S) * z ^ s) * ∑ s ∈ range 13, (Q.coeff s : S) * z ^ s =
      ∑ u ∈ range 26, ((P * Q).coeff u : S) * z ^ u := by
  have h := eval₂_mul (p := P) (q := Q) (Nat.castRingHom S) z
  rw [eval₂_eq_sum_range' _ hP, eval₂_eq_sum_range' _ hQ,
    eval₂_eq_sum_range' _ (show (P * Q).natDegree < 26 from lt_of_le_of_lt natDegree_mul_le (by omega))] at h
  exact h.symm
theorem conv_lt (a b i j u : ℕ) (hu : u < 26) : (part a i * part b j).coeff u < 32 := by
  rw [coeff_mul]
  have := sum_le_card_nsmul (antidiagonal u) (fun p => (part a i).coeff p.1 * (part b j).coeff p.2) 1
    fun p _ => Nat.mul_le_mul (part_le a i p.1) (part_le b j p.2)
  rw [Nat.card_antidiagonal] at this
  simp only [smul_eq_mul] at this
  omega
theorem ev_part {a i h : ℕ} (ha : a < 2 ^ 64) (hi : i < 5) (hh : Holes 64 i h) :
    ev x (a &&& h) = x ^ i * ∑ s ∈ range 13, ((part a i).coeff s : R) * (x ^ 5) ^ s := by
  rw [and_holes ha hi hh, ev_pow_mul, ev_base32 x _ _ fun u _ => lt_of_le_of_lt (part_le a i u) (by norm_num)]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  rw [← ev_mod_two x, Nat.mod_eq_of_lt (lt_of_le_of_lt (part_le a i s) (by norm_num))]
/-- The integer product of two parts holds their carry-less product at the places of its class. -/
theorem part_mul {a b i j h h' C : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hi : i < 5) (hj : j < 5) (hh : Holes 64 i h)
    (hh' : Holes 64 j h') (hC : Holes 128 ((i + j) % 5) C) :
    ev x (((a &&& h) * (b &&& h')) &&& C) = ev x (a &&& h) * ev x (b &&& h') := by
  have lt : (a &&& h) * (b &&& h') < 2 ^ 128 :=
    lt_of_lt_of_eq (Nat.mul_lt_mul'' (lt_of_le_of_lt Nat.and_le_left ha) (lt_of_le_of_lt Nat.and_le_left hb)) (by norm_num)
  set T := part a i * part b j
  have e : (a &&& h) * (b &&& h') = 2 ^ (i + j) * base32 T.coeff 26 := by
    have := conv (32 : ℕ) _ _ (part_natDegree a i) (part_natDegree b j)
    simp only [Nat.cast_id] at this
    rw [and_holes ha hi hh, and_holes hb hj hh', base32, base32, base32, ← this]; ring
  have bits := (base32_bits _ 26 (conv_lt a b i j)).2
  have e2 : ((a &&& h) * (b &&& h')) &&& C = 2 ^ (i + j) * base32 (fun u => T.coeff u % 2) 26 := by
    refine Nat.eq_of_testBit_eq fun p => ?_
    have hp : 128 ≤ p → ((a &&& h) * (b &&& h')).testBit p = false := fun h =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le lt (Nat.pow_le_pow_right (by norm_num) h))
    rw [Nat.testBit_and, hC, Nat.testBit_two_pow_mul, (base32_bits _ 26 fun u _ => by omega).2]
    rw [e, Nat.testBit_two_pow_mul, bits] at hp ⊢
    by_cases h1 : i + j ≤ p
    · by_cases h2 : (p - (i + j)) % 5 = 0
      · rw [h2] at hp ⊢
        by_cases h3 : p < 128
        · simp [h3, show p % 5 = (i + j) % 5 by omega, T]
        · have := hp (by omega)
          simp only [Nat.testBit_zero, Nat.mod_mod] at this ⊢
          rw [this]; simp
      · have : (T.coeff ((p - (i + j)) / 5) % 2).testBit ((p - (i + j)) % 5) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
            (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ _ by omega)))
        simp [this, show ¬ p % 5 = (i + j) % 5 by omega]
    · simp [h1]
  rw [e2, ev_pow_mul, ev_base32 x _ _ fun u _ => by omega, ev_part x ha hi hh, ev_part x hb hj hh']
  simp only [ev_mod_two]
  rw [← conv _ _ _ (part_natDegree a i) (part_natDegree b j)]; ring

end Refine.Nunatak.Gf
