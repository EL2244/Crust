import Mathlib
/-! Ideal-norm steps. O: any Dedekind domain, free and finite over Z (e.g. a ring of integers). -/
namespace RoughIdeals
variable {O : Type*} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
  [Infinite O]

/-- All primes of a have norm > P. -/
def Rough (a : Ideal O) (P : ℕ) : Prop := ∀ p : Ideal O, p.IsPrime → a ≤ p → P < Ideal.absNorm p

/-- A proper ideal containing a rough ideal has norm > P. -/
theorem proper_norm_gt (a J : Ideal O) (P : ℕ) (ha : Rough a P) (haJ : a ≤ J) (hJ : J ≠ ⊤) :
    P < Ideal.absNorm J := by
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    have := ha ⊥ Ideal.isPrime_bot haJ
    simp at this
  have hd := Ideal.absNorm_dvd_absNorm_of_le hJm
  have hn : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact (ha m hm.isPrime (haJ.trans hJm)).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

/-- A nonzero ideal (the denominator) of norm <= P is prime to a rough ideal. -/
theorem coprime_of_norm_le (a D : Ideal O) (P : ℕ) (ha : Rough a P) (hD0 : D ≠ ⊥)
    (hD : Ideal.absNorm D ≤ P) : D ⊔ a = ⊤ := by
  by_contra h
  have h1 := proper_norm_gt a (D ⊔ a) P ha le_sup_right h
  have hd := Ideal.absNorm_dvd_absNorm_of_le (le_sup_left : D ≤ D ⊔ a)
  have hn : Ideal.absNorm D ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  omega

#print axioms proper_norm_gt
#print axioms coprime_of_norm_le
end RoughIdeals
