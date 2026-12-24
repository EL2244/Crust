import Sylvanite.Spec.Ring
/-!
The value form of ring elements (what the NTT computes) and the conjugation `X ↦ X⁻¹`.
-/
namespace Sylvanite

/-- `k` with its low `n` bits reversed. -/
def brv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => k % 2 * 2 ^ n + brv n (k / 2)

/-- The point of output `i` of the transform of size `2^logn`. -/
def nttPoint {A : Type} [Monoid A] (logn : ℕ) (ψ : A) (i : ℕ) : A := ψ ^ (2 * brv logn i + 1)

namespace Neg
variable {A : Type} [CommRing A] {N : ℕ}

theorem nttPoint_pow (logn : ℕ) {ψ : A} (h : ψ ^ N = -1) (i : ℕ) : nttPoint logn ψ i ^ N = -1 := by
  rw [nttPoint, ← pow_mul, mul_comm, pow_mul, h, pow_succ, pow_mul]; simp

/-- The values of a ring element at the points of the transform; meant for `N = 2^logn`. -/
noncomputable def ntt (logn : ℕ) (ψ : A) (h : ψ ^ N = -1) : Neg A N →+* (Fin N → A) :=
  RingHom.pi fun i => evalAt (RingHom.id A) (nttPoint logn ψ i) (nttPoint_pow logn h i)

/-- `X ↦ X⁻¹ = X^(2N-1)`. -/
noncomputable def conj [NeZero N] : Neg A N →+* Neg A N :=
  evalAt (AdjoinRoot.of _) (x A N ^ (2 * N - 1)) (by
    obtain ⟨m, hm⟩ : ∃ m, 2 * N - 1 = 2 * m + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
    rw [← pow_mul, mul_comm, pow_mul, x_pow, hm, pow_succ, pow_mul]; simp)

end Neg
end Sylvanite
