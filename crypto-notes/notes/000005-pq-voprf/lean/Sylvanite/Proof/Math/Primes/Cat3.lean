import Sylvanite.Spec.Math.Primes.Cat3
set_option maxRecDepth 4096

namespace PrimeCert.Cat3

theorem prime_41 : Nat.Prime 41 := by norm_num
theorem prime_467 : Nat.Prime 467 := by norm_num
theorem prime_31 : Nat.Prime 31 := by norm_num
theorem prime_341993 : Nat.Prime 341993 :=
  prime_of_check _ [(2, 3, 3), (7, 1, 2), (31, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_31 nil_prime))) (by decide +kernel)
theorem prime_19 : Nat.Prime 19 := by norm_num
theorem prime_29 : Nat.Prime 29 := by norm_num
theorem prime_66179 : Nat.Prime 66179 :=
  prime_of_check _ [(2, 1, 2), (7, 1, 2), (29, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_29 nil_prime))) (by decide +kernel)
theorem prime_283 : Nat.Prime 283 := by norm_num
theorem prime_1733 : Nat.Prime 1733 := by norm_num
theorem prime_251571340144906464887 : Nat.Prime 251571340144906464887 :=
  prime_of_check _ [(2, 1, 5), (7, 1, 2), (283, 1, 2), (1733, 1, 2)] 5657233
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_283 (cons_prime prime_1733 nil_prime)))) (by decide +kernel)
theorem prime_7591825312069092812529088489 : Nat.Prime 7591825312069092812529088489 :=
  prime_of_check _ [(2, 3, 17), (3, 1, 2), (19, 1, 2), (66179, 1, 2), (251571340144906464887, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_19 (cons_prime prime_66179 (cons_prime prime_251571340144906464887 nil_prime))))) (by decide +kernel)
theorem prime_569 : Nat.Prime 569 := by norm_num
theorem prime_451361 : Nat.Prime 451361 :=
  prime_of_check _ [(2, 5, 3), (5, 1, 2)] 100
    (cons_prime prime_2 (cons_prime prime_5 nil_prime)) (by decide +kernel)
theorem prime_10373248362524376656981089993 : Nat.Prime 10373248362524376656981089993 :=
  prime_of_check _ [(2, 3, 5), (3, 1, 2), (569, 1, 2), (451361, 1, 2)] 5422371562
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_569 (cons_prime prime_451361 nil_prime)))) (by decide +kernel)
theorem prime_117472471858302646489372312045099443493092415281932378209632111420218840383981562415120945605836313737559627085142137491047008421 : Nat.Prime 117472471858302646489372312045099443493092415281932378209632111420218840383981562415120945605836313737559627085142137491047008421 :=
  prime_of_check _ [(2, 2, 2), (3, 1, 2), (5, 1, 2), (7, 1, 2), (41, 1, 2), (467, 1, 2), (341993, 1, 2), (7591825312069092812529088489, 1, 2), (10373248362524376656981089993, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_7 (cons_prime prime_41 (cons_prime prime_467 (cons_prime prime_341993 (cons_prime prime_7591825312069092812529088489 (cons_prime prime_10373248362524376656981089993 nil_prime))))))))) (by decide +kernel)
theorem g_factors : ∃ C : ℕ, C.Prime ∧ 8443392 * C = g := ⟨_, prime_117472471858302646489372312045099443493092415281932378209632111420218840383981562415120945605836313737559627085142137491047008421, by decide +kernel⟩
def lFactors : List ℕ := [37718617, 22325029553, 29604497655480319277, 534471201403001522843892223]
theorem l_eq : lFactors.prod = l := by decide +kernel
theorem lFactors_prime : ∀ r ∈ lFactors, r.Prime ∧ 2 ^ 20 < r := by
  simp only [lFactors, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨prime_37718617, by decide +kernel⟩, ⟨prime_22325029553, by decide +kernel⟩, ⟨prime_29604497655480319277, by decide +kernel⟩, ⟨prime_534471201403001522843892223, by decide +kernel⟩⟩
theorem sizes : 2 ^ 202 ≤ l ∧ 2 ^ 404 ≤ g := by decide +kernel
end PrimeCert.Cat3
