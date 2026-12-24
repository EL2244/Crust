import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
/-!
For primes `q` and `e` with `e ∣ q - 1`, and `β ≠ 0` with `β ^ ((q - 1) / e) ≠ 1`, the polynomial `X ^ e - β` is
irreducible over `ZMod q`.
-/
open Polynomial
namespace Sylvanite

theorem irreducible_of_pow {q e : ℕ} [Fact q.Prime] {β : ZMod q} (he : e.Prime) (hd : e ∣ q - 1)
    (h0 : β ≠ 0) (h : β ^ ((q - 1) / e) ≠ 1) : Irreducible (X ^ e - C β) := by
  refine X_pow_sub_C_irreducible_of_prime he fun b hb => h ?_
  rw [← hb, ← pow_mul, Nat.mul_div_cancel' hd]
  exact ZMod.pow_card_sub_one_eq_one fun e0 => h0 (by rw [← hb, e0, zero_pow he.ne_zero])

end Sylvanite
