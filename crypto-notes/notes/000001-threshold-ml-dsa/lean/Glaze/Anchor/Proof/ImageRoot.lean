import Glaze.Lasting.Witness.Primes
import Glaze.Samples.Statement
/-! # The 256 roots of `X^256 + 1` modulo `Q` -/
namespace Glaze.Anchor
open Glaze.Samples (Q)

/-- In a field where `ζ^256 = -1 ≠ 1`, the odd powers of `ζ` are 256 distinct roots of `X^256 + 1`. -/
theorem odd_powers {F : Type} [Field F] {ζ : F} (h : ζ ^ 256 = -1) (h2 : (-1 : F) ≠ 1) :
    (Function.Injective fun i : Fin 256 => ζ ^ (2 * (i : ℕ) + 1)) ∧ ∀ i : Fin 256, (ζ ^ (2 * (i : ℕ) + 1)) ^ 256 = -1 := by
  refine ⟨fun i j e => ?_, fun i => ?_⟩
  · have o : orderOf ζ = 2 ^ (8 + 1) := orderOf_eq_prime_pow (p := 2) (n := 8)
      (by rw [show 2 ^ 8 = 256 from rfl, h]; exact h2) (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, h]; simp)
    have hp : IsPrimitiveRoot ζ 512 := by simpa [o] using IsPrimitiveRoot.orderOf ζ
    have := hp.pow_inj (i := 2 * (i : ℕ) + 1) (j := 2 * (j : ℕ) + 1) (by omega) (by omega) e
    exact Fin.ext (by omega)
  · rw [← pow_mul, mul_comm, pow_mul, h]
    exact Odd.neg_one_pow ⟨i, rfl⟩

theorem primeQ : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩

theorem zeta_pow : (1180628726240342629682093273830910761442 : ZMod Q) ^ 256 = -1 := by decide +kernel

theorem neg_one_ne : (-1 : ZMod Q) ≠ 1 := by decide +kernel

/-- The ring splits: `X^256 + 1` has 256 distinct roots modulo `Q`. -/
theorem exists_roots : ∃ ψ : Fin 256 → ZMod Q, Function.Injective ψ ∧ ∀ i, ψ i ^ 256 = -1 :=
  have := primeQ
  ⟨_, odd_powers zeta_pow neg_one_ne⟩

end Glaze.Anchor
