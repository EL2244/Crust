import Ml87.Common.MLDSA
-- A copy of `Moulin.Statement.Field`, cut to what is used here, with no constant changed.
/-! # The prime field of the engine's shares

Parties share values modulo a prime `P` of 44 bits, the same at both parameter sets. It equals `prime` in `Game/Statement/Row`. The proof below
shows that it is prime.

The chance `P^-3`, about `2^-131.7`, that a false value passes a check enters the bounds in two ways, and neither is stated here. Each first step of a pool
at an honest party pays `2/P^3` for the check of links by MACs, whose keys lie in the cubic extension `Ext` (`Game/Statement/Pool` and `Realize`). A run of the engine pays `P^-3` inside
`2^-130.7`, for three lanes of weights in `F_P` (toss 2 in `Moulin/Engine/Party`). -/
noncomputable section
namespace Moulin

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

end Moulin
