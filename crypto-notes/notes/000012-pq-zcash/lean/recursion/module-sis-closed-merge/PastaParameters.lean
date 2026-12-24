import MultilinearValueGaussian
import ShiftedCoinsLeftoverHash
/-! Lemmas 11 and 15(a) at the smaller Pasta prime. -/
open Finset MeasureTheory
open scoped ComplexOrder
namespace MultilinearGauss

/-- Lucas's test, from a list of the prime factors of n - 1 -/
theorem lucas_list (n a : ℕ) (l : List ℕ) (h1 : (a : ZMod n) ^ (n - 1) = 1) (hl : n - 1 = l.prod)
    (hp : ∀ q ∈ l, q.Prime ∧ (a : ZMod n) ^ ((n - 1) / q) ≠ 1) : n.Prime :=
  lucas_primality n a h1 fun q hq hd => by
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).1 (hl ▸ hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hp b hb).1).1 hqb
    exact (hp _ hb).2

theorem prime_1197907 : Nat.Prime 1197907 := by
  refine lucas_list _ 3 [2, 3, 53, 3767] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 3767 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_6942563 : Nat.Prime 6942563 := by
  refine lucas_list _ 2 [2, 11, 17, 19, 977] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 977 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_41655379 : Nat.Prime 41655379 := by
  refine lucas_list _ 2 [2, 3, 6942563] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 3 ∨ q = 6942563 := by simpa using hq
  rcases this with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_6942563, by reduce_mod_char; decide +kernel⟩
theorem prime_22160661629 : Nat.Prime 22160661629 := by
  refine lucas_list _ 3 [2, 2, 7, 19, 41655379] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 7 ∨ q = 19 ∨ q = 41655379 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_41655379, by reduce_mod_char; decide +kernel⟩
theorem prime_417677162933 : Nat.Prime 417677162933 := by
  refine lucas_list _ 2 [2, 2, 59, 1973, 897019] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 59 ∨ q = 1973 ∨ q = 897019 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_325086459374267 : Nat.Prime 325086459374267 := by
  refine lucas_list _ 2 [2, 509, 413527, 772231] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 509 ∨ q = 413527 ∨ q = 772231 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
theorem prime_539204044132271846773 : Nat.Prime 539204044132271846773 := by
  refine lucas_list _ 5 [2, 2, 3, 3, 3, 3, 3, 89, 14923, 417677162933] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 3 ∨ q = 89 ∨ q = 14923 ∨ q = 417677162933 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_417677162933, by reduce_mod_char; decide +kernel⟩
theorem prime_8999194758858563409123804352480028797519453 : Nat.Prime 8999194758858563409123804352480028797519453 := by
  refine lucas_list _ 2 [2, 2, 3, 3, 3, 3, 11, 2531, 115603, 1197907, 22160661629, 325086459374267] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 2531 ∨ q = 115603 ∨ q = 1197907 ∨ q = 22160661629 ∨ q = 325086459374267 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1197907, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_22160661629, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_325086459374267, by reduce_mod_char; decide +kernel⟩
theorem prime_28948022309329048855892746252171976963363056481941560715954676764349967630337 : Nat.Prime 28948022309329048855892746252171976963363056481941560715954676764349967630337 := by
  refine lucas_list _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 463, 539204044132271846773, 8999194758858563409123804352480028797519453] (by reduce_mod_char) (by norm_num) fun q hq => ?_
  have : q = 2 ∨ q = 3 ∨ q = 463 ∨ q = 539204044132271846773 ∨ q = 8999194758858563409123804352480028797519453 := by simpa using hq
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_539204044132271846773, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_8999194758858563409123804352480028797519453, by reduce_mod_char; decide +kernel⟩

def pasta : ℕ := 2 ^ 254 + 45560315531419706090280762371685220353
instance : Fact pasta.Prime := ⟨by
  rw [show pasta = 28948022309329048855892746252171976963363056481941560715954676764349967630337 by norm_num [pasta]]
  exact prime_28948022309329048855892746252171976963363056481941560715954676764349967630337⟩
theorem pasta_ge : (2:ℝ) ^ 254 ≤ pasta ∧ (pasta:ℝ) ≤ 2 ^ 255 := by
  constructor <;> norm_num [pasta]

set_option exponentiation.threshold 3000 in
/-- Lemma 11 at l = 11, s = 5.86: the means are at most 2^-246 and 606 / 2^254 < 2^-244.7 -/
theorem lemma11_pasta (D : Measure ℤ) [IsProbabilityMeasure D] (hD : IsGauss 5.86 D) :
    let E := fun (x : Cube 11 → ℤ) (r : Fin 11 → ZMod pasta) => mle (fun u => (x u : ZMod pasta)) r = 0
    avg 11 (fun r => pasta * (Measure.pi fun _ => D).real {x | E x r} - 1) ≤ 1 / 2 ^ 246 ∧
    (pasta:ℝ) ^ 2 * avg 11 (fun r => avg 11 fun r' =>
      (Measure.pi fun _ => D).real {x | E x r ∧ E x r'}) - 1 ≤ 606 / 2 ^ 254 := by
  intro E
  obtain ⟨p1, p2⟩ := pasta_ge
  have A := mle_zero_gauss pasta 5.86 (by norm_num) (le_trans (by norm_num) p1) D hD 11
  refine ⟨A.2.2.1.trans ?_, (A.2.2.2 (by norm_num [pasta])).trans ?_⟩
  · calc _ ≤ 2 * 11 ^ 2 / 2 ^ 254 + (11 * (2 / 5.86) ^ (2 ^ 9) + 2 ^ 255 * (1 / 5.86 : ℝ) ^ (2 ^ 11)) := by
          push_cast; gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 5 * 11 ^ 2 / 2 ^ 254 + (2 ^ 255) ^ 2 * (11 * (2 / 5.86) ^ (2 ^ 9) + (1 / 5.86 : ℝ) ^ (2 ^ 11)) := by
          push_cast; gcongr
      _ ≤ _ := by norm_num
set_option exponentiation.threshold 3000 in
example : (606 / 2 ^ 254 : ℝ) ^ 10 < 1 / 2 ^ 2447 := by norm_num
end MultilinearGauss

namespace ShiftedCoins
open Classical MultilinearGauss
set_option exponentiation.threshold 9000 in
/-- Lemma 15(a) for a universal family from 8,640 uniform bits to 32 field elements -/
theorem lossy_digest {K : Type*} [Fintype K] [Nonempty K] (B : K → (Fin 8640 → Bool) → Fin 32 → ZMod pasta)
    (hU : ∀ a b, a ≠ b → ∑ k, (if B k a = B k b then unif K else 0) ≤ unif (Fin 32 → ZMod pasta)) :
    ∑ k, (if 1 / 2 ^ 300 < chi2 (push (B k) fun _ => unif (Fin 8640 → Bool)) then unif K else 0)
      ≤ 1 / 2 ^ 211 := by
  have c : (Fintype.card (Fin 8640 → Bool) : ℝ) = 2 ^ 8640 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
  have c' : (Fintype.card (Fin 32 → ZMod pasta) : ℝ) = pasta ^ 32 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_cast
  have := lhl_markov B (fun _ => unif (Fin 8640 → Bool)) (fun _ => by unfold unif; positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, unif, c]; field_simp) (by convert hU) (1 / 2 ^ 300) (by positivity)
  refine le_trans (by convert this) ?_
  rw [sum_const, card_univ, nsmul_eq_mul, unif, c, c']
  norm_num [pasta]
end ShiftedCoins
#print axioms MultilinearGauss.lemma11_pasta
#print axioms ShiftedCoins.lossy_digest
