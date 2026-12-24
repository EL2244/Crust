import Ml87.Glaze.Game.Proof.Fixed.CentreKey
-- A copy of `Common.Tools.RingConj`, cut to what is used here.
/-! # The conjugate a* = a(X⁻¹), and inner products of ring products -/
noncomputable section
namespace Common.Negacyclic
open Classical Finset Function
variable {S : Type} [CommRing S] {n : ℕ}

theorem conj_conj (a : Fin 256 → S) : conj (conj a) = a := funext fun m => by
  by_cases h : m = 0 <;> simp [conj, h]
/-- The map `X ↦ X⁻¹ = -X^255` on the quotient ring. -/
def invert : Rg S →+* Rg S := AdjoinRoot.lift (AdjoinRoot.of _) (-ρ ^ 255) (by
  have : (-(ρ : Rg S) ^ 255) ^ 256 = -1 := by
    rw [Even.neg_pow ⟨128, rfl⟩, ← pow_mul, mul_comm, pow_mul, ρ_pow]; exact Odd.neg_one_pow ⟨127, rfl⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, this, neg_add_cancel])
theorem invert_pow (k : ℕ) : invert ((ρ : Rg S) ^ k) * ρ ^ k = 1 := by
  have : invert (ρ : Rg S) = -ρ ^ 255 := AdjoinRoot.lift_root _
  rw [map_pow, this, ← mul_pow, neg_mul, ← pow_succ, ρ_pow, neg_neg, one_pow]
theorem ev_conj (a : Fin 256 → S) : ev (conj a) = invert (ev a) := by
  simp only [ev, map_sum, map_mul]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  have e : invert (AdjoinRoot.of _ (a m) : Rg S) = AdjoinRoot.of _ (a m) := AdjoinRoot.lift_of _
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg, e]
  split_ifs with h
  · simp [h]
  · have h1 : (-m).val + m.val = 256 := by
      have := m.2; have : m.val ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg, if_neg h]; omega
    have h2 : (ρ : Rg S) ^ (-m).val * ρ ^ m.val = -1 := by rw [← pow_add, h1, ρ_pow]
    have h3 := invert_pow (S := S) m
    rw [map_neg]
    linear_combination (-AdjoinRoot.of _ (a m) * invert (ρ ^ m.val)) * h2 + (AdjoinRoot.of _ (a m) * ρ ^ (-m).val) * h3
theorem conj_mul (a b : Fin 256 → S) : conj (mul a b) = mul (conj a) (conj b) :=
  ev_injective (by simp only [ev_conj, ev_mul, map_mul])
/-- `a a*` is its own conjugate. -/
theorem conj_mul_conj (a : Fin 256 → S) : conj (mul a (conj a)) = mul a (conj a) := by
  rw [conj_mul, conj_conj, mul_comm']

/-- The inner product is the constant coefficient of `a b*`. -/
theorem dot_eq (a b : Fin 256 → S) : ∑ k, a k * b k = mul a (conj b) 0 := by
  rw [mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0 <;> simp [conj, h]
end Common.Negacyclic
