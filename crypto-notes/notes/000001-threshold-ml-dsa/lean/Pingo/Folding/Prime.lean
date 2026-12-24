import Pingo.Statement.Basic
import Mathlib.NumberTheory.LucasPrimality

/-! # The number `2^255 - 19` is prime

A Pratt certificate. For each prime `p` of the tree, a base `a` has order `p - 1` modulo `p`, which the kernel checks by
powers modulo `p` along the prime factors of `p - 1` (Lucas's test). -/
namespace Pingo.Folding

/-- `a ^ e` modulo `p` by squaring, for `e < 2 ^ t`. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | t + 1, e => if e % 2 = 1 then power p a t (e / 2) ^ 2 * a % p else power p a t (e / 2) ^ 2 % p

theorem power_eq (p a : ℕ) : ∀ t e, e < 2 ^ t → power p a t e = a ^ e % p
  | 0, e, h => by obtain rfl : e = 0 := by simpa using h
                  simp [power]
  | t + 1, e, h => by
    have ih := power_eq p a t (e / 2) (by rw [pow_succ] at h; omega)
    have he : e = e / 2 * 2 + e % 2 := by omega
    rw [power, ih]
    split_ifs with o
    · conv_rhs => rw [he, o, pow_succ, pow_mul]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have z : e % 2 = 0 := by omega
      conv_rhs => rw [he, z, add_zero, pow_mul]
      rw [← Nat.pow_mod]

/-- The test of one node of the certificate: `L` multiplies to `p - 1`, and `a` has order `p - 1`. -/
def passes (p a : ℕ) (L : List ℕ) : Bool :=
  1 < p && p < 2 ^ 256 && L.prod == p - 1 && power p a 256 (p - 1) == 1 && L.all fun r => power p a 256 ((p - 1) / r) != 1

theorem lucas (p a : ℕ) (L : List ℕ) (hL : ∀ r ∈ L, r.Prime) (h : passes p a L = true) : p.Prime := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have key : ∀ e ≤ p - 1, (power p a 256 e = 1 ↔ (a : ZMod p) ^ e = 1) := fun e he => by
    rw [power_eq p a 256 e (by omega), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt h1]
  refine lucas_primality p a ((key _ le_rfl).1 h4) fun r hr hd => ?_
  obtain ⟨b, hb, hrb⟩ := (Prime.dvd_prod_iff hr.prime).1 (h3 ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hr (hL b hb)).1 hrb]
  exact fun e => h5 b hb ((key _ (Nat.div_le_self _ _)).2 e)

theorem prime_569003 : Nat.Prime 569003 :=
  lucas _ 2 [2, 7, 97, 419]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_2437 : Nat.Prime 2437 :=
  lucas _ 2 [2, 2, 3, 7, 29]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_2773320623 : Nat.Prime 2773320623 :=
  lucas _ 5 [2, 2437, 569003]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_2437, prime_569003]; norm_num)
    (by decide +kernel)
theorem prime_72106336199 : Nat.Prime 72106336199 :=
  lucas _ 7 [2, 13, 2773320623]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_2773320623]; norm_num)
    (by decide +kernel)
theorem prime_8574133 : Nat.Prime 8574133 :=
  lucas _ 2 [2, 2, 3, 7, 103, 991]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_191951_16 : Nat.Prime 1919519569386763 :=
  lucas _ 2 [2, 3, 7, 19, 47, 47, 127, 8574133]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_8574133]; norm_num)
    (by decide +kernel)
theorem prime_9463 : Nat.Prime 9463 :=
  lucas _ 3 [2, 3, 19, 83]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_37853 : Nat.Prime 37853 :=
  lucas _ 2 [2, 2, 9463]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_9463]; norm_num)
    (by decide +kernel)
theorem prime_75707 : Nat.Prime 75707 :=
  lucas _ 2 [2, 37853]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_37853]; norm_num)
    (by decide +kernel)
theorem prime_754457_35 : Nat.Prime 75445702479781427272750846543864801 :=
  lucas _ 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_75707, prime_72106336199, prime_191951_16]; norm_num)
    (by decide +kernel)
theorem prime_132049 : Nat.Prime 132049 :=
  lucas _ 26 [2, 2, 2, 2, 3, 3, 7, 131]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_1723 : Nat.Prime 1723 :=
  lucas _ 3 [2, 3, 7, 41]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_430751 : Nat.Prime 430751 :=
  lucas _ 17 [2, 5, 5, 5, 1723]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_1723]; norm_num)
    (by decide +kernel)
theorem prime_4153 : Nat.Prime 4153 :=
  lucas _ 5 [2, 2, 2, 3, 173]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_317577_17 : Nat.Prime 31757755568855353 :=
  lucas _ 10 [2, 2, 2, 3, 31, 107, 223, 4153, 430751]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_4153, prime_430751]; norm_num)
    (by decide +kernel)
theorem prime_57467 : Nat.Prime 57467 :=
  lucas _ 2 [2, 59, 487]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_3727 : Nat.Prime 3727 :=
  lucas _ 3 [2, 3, 3, 3, 3, 23]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_1923133 : Nat.Prime 1923133 :=
  lucas _ 2 [2, 2, 3, 43, 3727]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_3727]; norm_num)
    (by decide +kernel)
theorem prime_740582_71 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 :=
  lucas _ 2 [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_57467, prime_132049, prime_1923133, prime_317577_17, prime_754457_35]; norm_num)
    (by decide +kernel)
theorem prime_32573 : Nat.Prime 32573 :=
  lucas _ 2 [2, 2, 17, 479]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; norm_num)
    (by decide +kernel)
theorem prime_65147 : Nat.Prime 65147 :=
  lucas _ 2 [2, 32573]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_32573]; norm_num)
    (by decide +kernel)
theorem prime_578960_77 : Nat.Prime 57896044618658097711785492504343953926634992332820282019728792003956564819949 :=
  lucas _ 2 [2, 2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, prime_65147, prime_740582_71]; norm_num)
    (by decide +kernel)

/-- `2^255 - 19` is prime. -/
theorem prime_prime : prime.Prime := by
  rw [show prime = 57896044618658097711785492504343953926634992332820282019728792003956564819949 by decide +kernel]
  exact prime_578960_77

instance : Fact prime.Prime := ⟨prime_prime⟩

end Pingo.Folding
