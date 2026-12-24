import NistP.Inversion.SymbolWords
import NistP.Inversion.Count
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# The quadratic symbol modulo the primes of P-384 and P-521 from a constant number of steps
-/
namespace NistP.Inversion

set_option exponentiation.threshold 600

private theorem gcd_one (p : Nat) [hp : Fact p.Prime] {x : Nat} (h0 : 0 < x) (hx : x < p) :
    Int.gcd (p : Int) x = 1 := by
  simpa using (Nat.coprime_of_lt_prime h0.ne' hx hp.out)

theorem unit_384 {x : Nat} (h0 : 0 < x) (hx : x < P384.p) {n : Nat} (hn : 883 ≤ n) :
    (run halfDelta (start P384.p x) n).f = 1 ∨ (run halfDelta (start P384.p x) n).f = -1 :=
  halfDelta_384_unit _ _ (by have := P384.p_mod_four; omega) (by omega) (by omega)
    (by exact_mod_cast P384.p_upper.le) (gcd_one _ h0 hx) n hn

theorem unit_521 {x : Nat} (h0 : 0 < x) (hx : x < P521.p) {n : Nat} (hn : 1199 ≤ n) :
    (run halfDelta (start P521.p x) n).f = 1 ∨ (run halfDelta (start P521.p x) n).f = -1 :=
  halfDelta_521_unit _ _ (by have := P521.p_mod_four; omega) (by omega) (by omega)
    (by exact_mod_cast P521.p_upper.le) (gcd_one _ h0 hx) n hn

/-- STATUS: P-384, `0 < x < p`: with `K` blocks of two packed groups of `m, n ≥ 3` half-delta steps,
the mark `2^a` with `a ≥ 2 m, 2 n`, and
`K (m + n) ≥ 883` (for example 17 blocks of 26 + 26), `x` is a square modulo `p` exactly when the
sum over the blocks is even. The low bits at the start of each group and the signs of `f` between
blocks are those of the long numbers. -/
theorem isSquare_384 {m n a K : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a) (han : 2 * n ≤ a)
    (hK : 883 ≤ K * (m + n)) {x : Nat} (h0 : 0 < x) (hx : x < P384.p) :
    IsSquare (x : P384.F) ↔ blocksSum halfDelta m n a (start P384.p x) K = false := by
  simpa using isSquare_iff_blocksSum halfDelta_subtracts hm hn ham han P384.p
    (by have := P384.p_mod_four; omega) x K (unit_384 h0 hx hK)

/-- STATUS: The same for blocks whose result is negated, from `(-p, -x)`: a square exactly when the
sum is odd. -/
theorem isSquare_384_neg {m n a K : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a)
    (han : 2 * n ≤ a) (hK : 883 ≤ K * (m + n)) {x : Nat} (h0 : 0 < x) (hx : x < P384.p) :
    IsSquare (x : P384.F) ↔ negBlocksSum halfDelta m n a (start (-P384.p) (-x)) K = true := by
  simpa using isSquare_iff_negBlocksSum halfDelta_subtracts hm hn ham han P384.p
    P384.p_mod_four x K (unit_384 h0 hx hK)

/-- STATUS: P-521, `0 < x < p`: with `K` blocks of two packed groups of `m, n ≥ 3` half-delta steps,
the mark `2^a` with `a ≥ 2 m, 2 n`, and
`K (m + n) ≥ 1199` (for example 24 blocks of 25 + 25), `x` is a square modulo `p`
exactly when the sum over the blocks is even. The low bits at the start of each group and the signs of `f` between
blocks are those of the long numbers. -/
theorem isSquare_521 {m n a K : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (ham : 2 * m ≤ a) (han : 2 * n ≤ a)
    (hK : 1199 ≤ K * (m + n)) {x : Nat} (h0 : 0 < x) (hx : x < P521.p) :
    IsSquare (x : P521.F) ↔ blocksSum halfDelta m n a (start P521.p x) K = false := by
  simpa using isSquare_iff_blocksSum halfDelta_subtracts hm hn ham han P521.p
    (by have := P521.p_mod_four; omega) x K (unit_521 h0 hx hK)

-- The hypotheses hold for 17 blocks of 26 + 26 steps with the mark `2^55`.
example {x : Nat} (h0 : 0 < x) (hx : x < P384.p) :
    IsSquare (x : P384.F) ↔ blocksSum halfDelta 26 26 55 (start P384.p x) 17 = false :=
  isSquare_384 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 hx

end NistP.Inversion
