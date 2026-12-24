import Sylvanite.Spec.Lemmas.Math.Primes.Pock
import Sylvanite.Spec.Lemmas.Math.Primes.Ring
set_option maxRecDepth 4096

namespace PrimeCert.Cat3

theorem prime_2 : Nat.Prime 2 := by norm_num
theorem prime_3 : Nat.Prime 3 := by norm_num
theorem prime_23 : Nat.Prime 23 := by norm_num
theorem prime_239 : Nat.Prime 239 := by norm_num
theorem prime_13 : Nat.Prime 13 := by norm_num
theorem prime_53 : Nat.Prime 53 := by norm_num
theorem prime_37718617 : Nat.Prime 37718617 :=
  prime_of_check _ [(2, 3, 5), (3, 1, 2), (13, 1, 2), (53, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_13 (cons_prime prime_53 nil_prime)))) (by decide +kernel)
theorem prime_7 : Nat.Prime 7 := by norm_num
theorem prime_107 : Nat.Prime 107 := by norm_num
theorem prime_22325029553 : Nat.Prime 22325029553 :=
  prime_of_check _ [(2, 4, 3), (7, 2, 2), (107, 1, 2)] 14464
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_107 nil_prime))) (by decide +kernel)
theorem prime_199 : Nat.Prime 199 := by norm_num
theorem prime_5 : Nat.Prime 5 := by norm_num
theorem prime_121591 : Nat.Prime 121591 :=
  prime_of_check _ [(2, 1, 3), (3, 2, 2), (5, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 nil_prime))) (by decide +kernel)
theorem prime_29604497655480319277 : Nat.Prime 29604497655480319277 :=
  prime_of_check _ [(2, 2, 2), (199, 1, 2), (121591, 1, 2)] 29309930
    (cons_prime prime_2 (cons_prime prime_199 (cons_prime prime_121591 nil_prime))) (by decide +kernel)
theorem prime_109 : Nat.Prime 109 := by norm_num
theorem prime_10867 : Nat.Prime 10867 := by norm_num
theorem prime_17 : Nat.Prime 17 := by norm_num
theorem prime_1327 : Nat.Prime 1327 := by norm_num
theorem prime_3037 : Nat.Prime 3037 := by norm_num
theorem prime_3269708662883593573 : Nat.Prime 3269708662883593573 :=
  prime_of_check _ [(2, 2, 2), (3, 2, 2), (17, 1, 2), (1327, 1, 2), (3037, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_17 (cons_prime prime_1327 (cons_prime prime_3037 nil_prime))))) (by decide +kernel)
theorem prime_534471201403001522843892223 : Nat.Prime 534471201403001522843892223 :=
  prime_of_check _ [(2, 1, 3), (3, 1, 2), (23, 1, 2), (109, 1, 2), (10867, 1, 2), (3269708662883593573, 1, 2)] 0
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_23 (cons_prime prime_109 (cons_prime prime_10867 (cons_prime prime_3269708662883593573 nil_prime)))))) (by decide +kernel)
theorem prime_13215477764073358921468871052657245767725845650734959342595687553868555394298035212290774601331293027143915939998406371221353205455325012448951725554249777961686146770433586116845104634167195128003073 : Nat.Prime 13215477764073358921468871052657245767725845650734959342595687553868555394298035212290774601331293027143915939998406371221353205455325012448951725554249777961686146770433586116845104634167195128003073 :=
  prime_of_check _ [(2, 9, 5), (3, 1, 2), (23, 1, 2), (239, 1, 2), (37718617, 1, 2), (22325029553, 1, 2), (29604497655480319277, 1, 2), (534471201403001522843892223, 1, 2)] 100533899089817127703641958041074175460366294229498361760191899293811364
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_23 (cons_prime prime_239 (cons_prime prime_37718617 (cons_prime prime_22325029553 (cons_prime prime_29604497655480319277 (cons_prime prime_534471201403001522843892223 nil_prime)))))))) (by decide +kernel)
end PrimeCert.Cat3
