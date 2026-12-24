import Common.MLDSA
/-! # The prime field of the shares and its cubic extension

Parties share values modulo a prime `P` of 44 bits. MAC keys lie in the cubic extension `F = F_P[Y]/(Y^3 - 7)`, so that
one check fails with probability `P^-3`, about `2^-131.7`. Three values of `F_P` in a row are the coordinates of one element
of `F`. The two short proofs here only supply the field structures. -/
noncomputable section
namespace Moulin
open Polynomial

/-- The prime `P = 240 q 2^13 + 1`. -/
abbrev P : ℕ := 16476570255361
abbrev Fp := ZMod P

theorem prime_P : P.Prime := by
  refine lucas_primality 16476570255361 7 (by reduce_mod_char) fun r hr hd => ?_
  have h : r ∣ 2 ^ 17 * 3 * 5 * 8380417 := by norm_num at hd ⊢; exact hd
  have h' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8380417 := by
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
        · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h))
      · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h)))
    · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)))
  rcases h' with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide
instance : Fact P.Prime := ⟨prime_P⟩
theorem seven_no_cube (b : Fp) : b ^ 3 ≠ 7 := fun h => by
  have hb : b ≠ 0 := fun e => (by decide : (0 : ZMod 16476570255361) ≠ 7) (by rw [← h, e, zero_pow three_ne_zero])
  have h1 : (7 : Fp) ^ 5492190085120 = 1 := by rw [← h, ← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hb
  revert h1
  show ¬ (7 : ZMod 16476570255361) ^ 5492190085120 = 1
  reduce_mod_char; decide
instance : Fact (Irreducible (X ^ 3 - C 7 : Fp[X])) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three seven_no_cube⟩

/-- The field `F` of MAC keys and check values. -/
abbrev F := AdjoinRoot (X ^ 3 - C 7 : Fp[X])
/-- The basis `1, Y, Y^2`. -/
def basis : Module.Basis (Fin 3) Fp F :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Fp) three_ne_zero)).basis.reindex (finCongr natDegree_X_pow_sub_C)
/-- The three coordinates of an element. The inverse map gives the element `a_0 + a_1 Y + a_2 Y^2`. -/
def coords : F ≃ₗ[Fp] (Fin 3 → Fp) := basis.equivFun
instance : Fintype F := .ofEquiv _ coords.symm.toEquiv
end Moulin
