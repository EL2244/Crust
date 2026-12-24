import Refine.SeedEngine.Proof.Fields.Calc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime
/-! # The prime factors of 2^256 - 1, by Pratt certificates -/
namespace Refine.SeedEngine.Proof.Rings

theorem mem_of_prime_dvd {r : ℕ} {l : List ℕ} (hr : r.Prime) (hl : ∀ s ∈ l, s.Prime) (h : r ∣ l.prod) : r ∈ l :=
  mem_list_primes_of_dvd_prod hr.prime (fun s hs => (hl s hs).prime) h

/-- p is prime if a has the order p - 1 modulo p, where l lists the prime factors of p - 1. -/
theorem pratt (p a : ℕ) (l : List ℕ) (hl : ∀ s ∈ l, s.Prime)
    (h : l.prod = p - 1 ∧ powMod p a (p - 1) = 1 ∧ ∀ s ∈ l, powMod p a ((p - 1) / s) % p ≠ 1 % p) : p.Prime := by
  refine lucas_primality p a (by rw [← cast_powMod, h.2.1, Nat.cast_one]) fun r hr hd e => ?_
  refine h.2.2 r (mem_of_prime_dvd hr hl (h.1 ▸ hd)) ?_
  rw [← ZMod.natCast_eq_natCast_iff', cast_powMod, e, Nat.cast_one]

theorem prime_67280421310721 : Nat.Prime 67280421310721 :=
  pratt _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279] (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
theorem prime_18533742247 : Nat.Prime 18533742247 :=
  pratt _ 6 [2, 3, 3, 3, 181, 1896229] (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
theorem prime_116503103764643 : Nat.Prime 116503103764643 :=
  pratt _ 2 [18533742247, 2, 7, 449] (List.forall_mem_cons.2 ⟨prime_18533742247, by simp only [List.forall_mem_cons]; norm_num⟩)
    (by decide +kernel)
theorem prime_59649589127497217 : Nat.Prime 59649589127497217 :=
  pratt _ 3 [116503103764643, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (List.forall_mem_cons.2 ⟨prime_116503103764643, by simp only [List.forall_mem_cons]; norm_num⟩) (by decide +kernel)
theorem prime_55515497 : Nat.Prime 55515497 :=
  pratt _ 3 [2, 2, 2, 6939437] (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
theorem prime_733803839347 : Nat.Prime 733803839347 :=
  pratt _ 2 [55515497, 2, 3, 2203] (List.forall_mem_cons.2 ⟨prime_55515497, by simp only [List.forall_mem_cons]; norm_num⟩)
    (by decide +kernel)
theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  pratt _ 21 [733803839347, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497]
    (List.forall_mem_cons.2 ⟨prime_733803839347, by simp only [List.forall_mem_cons]; norm_num⟩) (by decide +kernel)

/-- The prime factors of 2^256 - 1. -/
def factors : List ℕ :=
  [5704689200685129054721, 59649589127497217, 67280421310721, 6700417, 274177, 65537, 641, 257, 17, 5, 3]

theorem factors_prime : ∀ s ∈ factors, s.Prime :=
  List.forall_mem_cons.2 ⟨prime_5704689200685129054721, List.forall_mem_cons.2 ⟨prime_59649589127497217,
    List.forall_mem_cons.2 ⟨prime_67280421310721, by simp only [List.forall_mem_cons]; norm_num⟩⟩⟩
theorem factors_prod : factors.prod = 2 ^ 256 - 1 := by decide +kernel

end Refine.SeedEngine.Proof.Rings
