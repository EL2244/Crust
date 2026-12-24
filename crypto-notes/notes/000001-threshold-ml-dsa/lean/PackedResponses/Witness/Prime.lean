import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
/-! # The field of the coin: 2^255 - 19 is prime, by a chain of Lucas certificates -/
namespace PackedResponses.Witness

theorem lucas (p a : ℕ) (U L : List ℕ) (hL : L.prod = p - 1) (hU : ∀ r ∈ L, r ∈ U) (hP : ∀ r ∈ U, r.Prime)
    (h1 : (a : ZMod p) ^ (p - 1) = 1) (h2 : ∀ r ∈ U, (a : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun r hr hd => ?_
  obtain ⟨b, hb, hrb⟩ := (Prime.dvd_prod_iff hr.prime).1 (hL ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hr (hP b (hU b hb))).1 hrb]
  exact h2 b (hU b hb)
theorem p0 : Nat.Prime 1923133 := by
  refine lucas _ 2 [2, 3, 43, 3727] [2, 2, 3, 43, 3727] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p1 : Nat.Prime 430751 := by
  refine lucas _ 17 [2, 5, 1723] [2, 5, 5, 5, 1723] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p2 : Nat.Prime 31757755568855353 := by
  refine lucas _ 10 [2, 3, 31, 107, 223, 4153, 430751] [2, 2, 2, 3, 31, 107, 223, 4153, 430751] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, p1⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p3 : Nat.Prime 569003 := by
  refine lucas _ 2 [2, 7, 97, 419] [2, 7, 97, 419] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p4 : Nat.Prime 2773320623 := by
  refine lucas _ 5 [2, 2437, 569003] [2, 2437, 569003] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, p3⟩
  · refine ⟨?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p5 : Nat.Prime 72106336199 := by
  refine lucas _ 7 [2, 13, 2773320623] [2, 13, 2773320623] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, p4⟩
  · refine ⟨?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p6 : Nat.Prime 8574133 := by
  refine lucas _ 2 [2, 3, 7, 103, 991] [2, 2, 3, 7, 103, 991] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p7 : Nat.Prime 1919519569386763 := by
  refine lucas _ 2 [2, 3, 7, 19, 47, 127, 8574133] [2, 3, 7, 19, 47, 47, 127, 8574133] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, p6⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p8 : Nat.Prime 75445702479781427272750846543864801 := by
  refine lucas _ 7 [2, 3, 5, 75707, 72106336199, 1919519569386763] [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, p5, p7⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p9 : Nat.Prime 74058212732561358302231226437062788676166966415465897661863160754340907 := by
  refine lucas _ 2 [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] [2, 3, 353, 57467, 132049, 1923133, 31757755568855353, 75445702479781427272750846543864801] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, p0, p2, p8⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
theorem p10 : Nat.Prime 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  refine lucas _ 2 [2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] [2, 2, 3, 65147, 74058212732561358302231226437062788676166966415465897661863160754340907] (by norm_num) (by decide +kernel) ?_ (by reduce_mod_char) ?_ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨by norm_num, by norm_num, by norm_num, p9⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> reduce_mod_char <;> decide +kernel
/-- The modulus of the coin is prime, so the claims on the coin and on marks apply to the field of proofs/packed-responses.md. -/
theorem coinPrime : Nat.Prime (2 ^ 255 - 19) := (by norm_num : 57896044618658097711785492504343953926634992332820282019728792003956564819949 = 2 ^ 255 - 19) ▸ p10
end PackedResponses.Witness
