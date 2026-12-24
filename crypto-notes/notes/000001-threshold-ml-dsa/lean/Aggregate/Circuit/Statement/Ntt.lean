import Aggregate.Circuit.Proof.Encoding.Bits
import Aggregate.Circuit.Statement.Bits
/-! # The NTT of FIPS 204 and line 9 of its Algorithm 8

BitRev8, NTT and its inverse (FIPS 204, Algorithms 41 to 43) are those of note 000014, on functions in place of arrays.
Line 9 of ML-DSA.Verify_internal (Algorithm 8) is written over them. Line 9 gives the vector w = A z - c t1 2^13. The plane block of a slot holds a decomposition of 32 w
- 1 mod q in bits (section 2 of specs/aggregate-inner-proof.md). -/

namespace Aggregate.Circuit.Ring

open Aggregate.Circuit

/-- The field of integers modulo q = 8,380,417, ML-DSA's prime. -/
abbrev F := ZMod 8380417
/-- A vector of 256 entries in `F`. It holds either an element of T_q in the NTT domain or the coefficients of an element
of R_q. -/
abbrev V := Fin 256 → F

/-- BitRev8 of FIPS 204, Algorithm 43, on the low 8 bits of `m`. -/
@[irreducible] def bitRev8 (m : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 m)

/-- The evaluation point `zetaAt i` is 1753^(2 `bitRev8 i` + 1) modulo q, the point zeta_i of equation (7.1) of FIPS 204.
It is a root of X^256 + 1 in the integers modulo q. -/
def zetaAt (i : ℕ) : F := (1753 : F) ^ (2 * bitRev8 i + 1)

/-- The forward NTT of FIPS 204, Algorithm 41. -/
@[irreducible] def ntt (w : V) : V := Seal.wrap <| fun i => (Standards.Fips204.NTT (.ofFn w))[i]

/-- The inverse NTT of FIPS 204, Algorithm 42. -/
@[irreducible] def intt (w : V) : V := Seal.wrap <| fun i => (Standards.Fips204.NTTinv (.ofFn w))[i]

/-- The vector `evalNtt w` evaluates the polynomial with coefficients `w` at the 256 points `zetaAt i`, giving the right
side of equation (7.1) of FIPS 204. Entry `i` is the sum over `j` of `w j` times `zetaAt i` to the power `j`, computed
in the integers modulo q. -/
def evalNtt (w : V) : V := fun i => ∑ j : Fin 256, w j * zetaAt i ^ (j : ℕ)

/-- The reduction of a polynomial with integer coefficients into `V`. It reads each coefficient modulo q. -/
def red (f : Poly) : V := fun n => (f n : F)
/-- The integer polynomial whose coefficients are the representatives in [0, q) of the entries of `w`. -/
def rep (w : V) : Poly := fun n => ((w n).val : ℤ)

/-- Line 9 of FIPS 204, Algorithm 8, where the argument `A` is the matrix already in the NTT domain. For each row `k`
below 6, it forms the entrywise difference (sum over m below 5 of A[k][m] NTT(z_m)) - NTT(c) NTT(t1[k] 2^d) and
applies `intt` to the whole difference. It returns the coefficients as representatives in [0, q), which are polynomial
`k` of the vector w in section 2 of specs/aggregate-inner-proof.md. -/
def line9 (A : Fin 6 → Fin 5 → V) (z : Fin 5 → Poly) (c : Poly) (t1 : Fin 6 → Poly) : Fin 6 → Poly :=
  fun k => rep (intt fun s =>
    (∑ m, A k m s * ntt (red (z m)) s) - ntt (red c) s * ntt (red fun n => t1 k n * 2 ^ d) s)

end Aggregate.Circuit.Ring
