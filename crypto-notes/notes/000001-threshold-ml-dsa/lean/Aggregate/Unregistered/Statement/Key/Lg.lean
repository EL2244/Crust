import Aggregate.Circuit.Statement.MessageRows
import Aggregate.Circuit.Statement.Ntt
/-! # Weights of the inverse transform and the slot sum of check 3

This module serves the ring check for unregistered keys, in section 5 of specs/unregistered-keys.md. It defines the weights
Lg_u of check 1, which evaluate the inverse number-theoretic transform of FIPS 204 at a point r, and a binary tree
that computes them. It also defines a recursion that computes the value us of check 3 coordinate by coordinate. The
statements claim that these computations are correct. The weights live in any commutative ring that is an algebra over
`F`, the integers modulo q, and the recursion runs in any commutative ring. -/

open Finset

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Ring
open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN)

section
variable {R : Type} [CommRing R] [Algebra F R]

/-- The weight 256^-1 prod_(i<8) (1 + (r / zt_u)^(2^i)), where zt_u is `zetaAt u` and the constants are mapped from `F`
into `R`. This is Lg_u of check 1 for unregistered keys without its factor on, so it is the weight of half 0. -/
noncomputable def lg (r : R) (u : ℕ) : R :=
  algebraMap F R (256 : F)⁻¹ * ∏ i ∈ range 8, (1 + (r * algebraMap F R (zetaAt u)⁻¹) ^ 2 ^ i)

/-- The value at node w of level d of a binary tree that computes the weights `lg`, reading the bits of the index from the
top. Every node of level 0 holds 256^-1. A node v of level d with value x gives plus = x + k r^(2^(7 - d)) x to its
child 2 v and 2 x - plus to its child 2 v + 1, where k is the inverse of `zetaAt` at v 2^(8 - d), raised to the power
2^(7 - d). -/
noncomputable def lgTree (r : R) : ℕ → ℕ → R
  | 0, _ => algebraMap F R (256 : F)⁻¹
  | d + 1, w =>
    let x := lgTree r d (w / 2)
    let plus := x + algebraMap F R ((zetaAt (w / 2 * 2 ^ (8 - d)))⁻¹ ^ 2 ^ (7 - d)) * (r ^ 2 ^ (7 - d) * x)
    if w % 2 = 0 then plus else 2 * x - plus

/-- The value at `r` of the polynomial whose 256 coefficients are `f`, that is sum_(j<256) f_j r^j in `R`. -/
def valueAt (r : R) (f : V) : R := ∑ j : Fin 256, algebraMap F R (f j) * r ^ (j : ℕ)

end

/-- This statement makes three claims for every commutative ring `R` that is an algebra over `F` and every point `r`.
First, for every vector `a`, the sum over u < 256 of `lg r u` times a_u is the value at `r` of the inverse transform
`intt a`. Second, level 8 of `lgTree` equals `lg r u` at each u < 256. Third, for any `n` vectors `a x` with weights
`ea x`, applying the weights `lg` to their weighted sum gives the weighted sum of the values at `r` of `intt (a x)`.
The third claim is the form that check 1 uses for the values a_a with a < 5. -/
def LgWeights : Prop := ∀ (R : Type) [CommRing R] [Algebra F R] (r : R),
  (∀ a : V, ∑ u : Fin 256, lg r u * algebraMap F R (a u) = valueAt r (intt a)) ∧
  (∀ u < 256, lgTree r 8 u = lg r u) ∧
  ∀ (n : ℕ) (ea : ℕ → R) (a : ℕ → V),
    ∑ u : Fin 256, lg r u * ∑ x ∈ range n, ea x * algebraMap F R (a x u) = ∑ x ∈ range n, ea x * valueAt r (intt (a x))

/-- The pair (`below`, `all`) after the lowest i coordinates of `xk` and `xs`, starting from (0, 1). The step on
coordinate i puts `f1` = xk_i xs_i and `f0` = 1 - xk_i - xs_i + f1, and it multiplies `all` by f0 + f1. From the
values before the step, the new `below` is f0 all + f1 below if bit i of `s` is set, and f0 below otherwise. -/
def indexRun {R : Type} [CommRing R] (xk xs : ℕ → R) (s : ℕ) : ℕ → R × R
  | 0 => (0, 1)
  | i + 1 =>
    let (below, all) := indexRun xk xs s i
    let f1 := xk i * xs i
    let f0 := 1 - xk i - xs i + f1
    let stay := f0 * below
    (stay + if s.testBit i then f0 * all + f1 * below - stay else 0, f0 * all + f1 * all)

/-- This statement claims that `indexRun` computes the value us of check 3 for unregistered keys. It holds for every
commutative ring, all points `xk` and `xs`, and every `s` at most 2^n. The first component after `n` coordinates, plus
the second if bit `n` of `s` is set, equals sum_(x<s) eq(xk, x) eq(xs, x), with eq taken over `n` coordinates as `eqN
n`. -/
def IndexSum : Prop := ∀ (R : Type) [CommRing R] (n s : ℕ) (xk xs : ℕ → R), s ≤ 2 ^ n →
  (indexRun xk xs s n).1 + (if s.testBit n then (indexRun xk xs s n).2 else 0) = ∑ x ∈ range s, eqN n xk x * eqN n xs x

/-- The conjunction of `LgWeights` and `IndexSum`. It claims that the weights of check 1 and the recursion for check 3 are
both correct. -/
def LgStmt : Prop := LgWeights ∧ IndexSum

end Aggregate.Circuit.Unregistered
