import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Common.Tools.RingConj`, cut to what is used here, with no constant changed.
/-! # The conjugate a* = a(X⁻¹), and products in the ring -/
noncomputable section
namespace Common.Negacyclic
open Classical Finset Function
variable {S : Type} [CommRing S] {n : ℕ}

/-- The product of two elements. -/
def mul (a b : Fin 256 → S) (k : Fin 256) : S := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
/-- The conjugate `a* = a(X⁻¹)`. -/
def conj (a : Fin 256 → S) (m : Fin 256) : S := if m = 0 then a 0 else -a (-m)

theorem ringMul_eq (a : Fin 256 → S) (v : Vec n S) (j : Fin n) : ringMul a v j = mul a (elt v j) := rfl
theorem ev_mul (a b : Fin 256 → S) : ev (mul a b) = ev a * ev b := by
  have := ev_ringMul (n := 1) a (fun i => b i.modNat) 0
  have e : elt (n := 1) (fun i => b i.modNat) 0 = b := funext fun k => by simp only [elt, modNat_pair]
  rw [← e, ← ringMul_eq]
  simpa only [e] using this
theorem mul_comm' (a b : Fin 256 → S) : mul a b = mul b a := ev_injective (by rw [ev_mul, ev_mul, mul_comm])
/-- A sum over the places of a vector, by element and coefficient. -/
theorem sum_places {M : Type} [AddCommMonoid M] (f : Fin (n * 256) → M) :
    ∑ p, f p = ∑ j, ∑ k, f (finProdFinEquiv (j, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
end Common.Negacyclic
