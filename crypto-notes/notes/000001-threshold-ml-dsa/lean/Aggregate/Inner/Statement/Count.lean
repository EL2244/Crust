import Aggregate.Inner.Statement.Basics
/-! # Single-round error counts of the inner proof

This module states bounds on the chance of single events in the inner proof under uniform draws, with no list decoding
and no nonce. It defines the weights and target of the ring switch of the opening
(section 9 of specs/aggregate-inner-proof.md). It states the error of the check in the exponent (section 6), and the
size of the fields `F` of the two halves with a bound on the mass of their draws (section 1). It defines the
points of the key table in each half, and it states upper bounds on the chance that all queries land in a
given set of positions or at positions whose points are roots of a non-zero polynomial (sections 3 and 5). These
counts serve the round errors of section 11. -/
open Compressed

open Finset Polynomial

namespace Aggregate.Iop.Inner

section Switch
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

/-- The ring switch's weights for a pair of challenges `ch = (ch_0, ch_1)`: `xi ch 0 = 1` and `xi ch (i + 1) = xi ch i *
c^(2^i)`, where c is `ch.1` for i < 32 and `ch.2` otherwise. This is the sequence xi_i of section 9 of specs/aggregate-inner-proof.md. -/
def xi (ch : E × E) : ℕ → E
  | 0 => 1
  | i + 1 => xi ch i * (if i / 32 = 0 then ch.1 else ch.2) ^ 2 ^ i

/-- The packed claim of the ring switch: the sum over i < 64 of `xi ch i` times the sum over z < 64 of basis element `β z`
times `s z` raised to 2^i. With `β z` the power X^z, this is h_grp = sum_i xi_i sum_z X^z frob^i(sl_z) of section 9 of
specs/aggregate-inner-proof.md. -/
noncomputable def switchTarget (β : Module.Basis (Fin 64) (ZMod 2) K) (ch : E × E)
    (s : Fin 64 → E) : E :=
  ∑ i ∈ range 64, xi ch i * ∑ z : Fin 64, algebraMap K E (β z) * s z ^ 2 ^ i

/-- The ring switch's weight at a point `p`: the sum over i < 64 of `xi ch i` times the product over k < `mu` of (1 + `rp
k`^(2^i) + `p k`). This is the sum of xi_i eq(frob^i(rp), p) over the first `mu` coordinates, the term Ring of section
9 of specs/aggregate-inner-proof.md. -/
def switchWeight (mu : ℕ) (ch : E × E) (rp p : ℕ → E) : E :=
  ∑ i ∈ range 64, xi ch i * ∏ k ∈ range mu, (1 + rp k ^ 2 ^ i + p k)

end Switch

/-- Claims the two bounds of the check in the exponent over a finite field `E`, for `m` bases and a width `w`. For a
non-zero integer vector `Δ` with every entry below `w` in size, uniform bases `η` that are all non-zero and have
product of `η t`^(`Δ t`) equal to 1 occur with chance at most `w` / |E|. For natural vectors `A` and `B` that differ,
with entrywise differences below `w` in size, the products of powers agree with chance at most (`w` + `m`) / |E|, with
no base refused. This bounds round R0 of section 6 of specs/aggregate-inner-proof.md. -/
def ExponentStmt : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] (m w : ℕ),
    (∀ Δ : Fin m → ℤ, Δ ≠ 0 → (∀ t, |Δ t| < w) →
      chance {η : Fin m → E | (∀ t, η t ≠ 0) ∧ ∏ t, η t ^ Δ t = 1} ≤ w / Fintype.card E) ∧
    ∀ A B : Fin m → ℕ, A ≠ B → (∀ t, |(A t : ℤ) - B t| < w) →
      chance {η : Fin m → E | ∏ t, η t ^ A t = ∏ t, η t ^ B t} ≤ (w + m) / Fintype.card E

/-- Claims, for each half `π`, that `prime π` is prime, that X^9 - 2 is irreducible over the integers modulo `prime π`,
and that `F π` has `prime π`^9 elements. So each `F π` is a field, the field F_hf of section 1 of specs/aggregate-inner-proof.md. -/
def FrontFieldsStmt : Prop :=
  ∀ π : Fin 2, (prime π).Prime ∧ Irreducible (X ^ 9 - C 2 : (ZMod (prime π))[X]) ∧
    Nat.card (F π) = prime π ^ 9

/-- Claims the mass bounds of a draw in `F π`, over a finite field `K` of characteristic 2 with a basis `β` of 64 elements
over GF(2). For each value `v`, nine uniform elements of `K` give `chalF` equal to `v` with chance at most `eps π`.
For a non-zero polynomial `Φ` in `m` variables over `F π`, `m` independent such draws are a root of `Φ` with chance at
most the total degree of `Φ` times `eps π`. These are the bounds e_hf of section 11 of specs/aggregate-inner-proof.md. -/
def MassStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (π : Fin 2),
    (∀ v : F π, chance {ws : Fin 9 → K | chalF β π (point ws) = v} ≤ eps π) ∧
    ∀ (m : ℕ) (Φ : MvPolynomial (Fin m) (F π)), Φ ≠ 0 →
      chance {ws : Fin m → Fin 9 → K |
        MvPolynomial.eval (fun i => chalF β π (point (ws i))) Φ = 0} ≤ Φ.totalDegree * eps π

/-- `gen` gives the generator of each half: 10 for half 0 and 5 for half 1. Section 3 of specs/aggregate-inner-proof.md
uses it to define the points of the key table. -/
def gen : Fin 2 → ℕ := ![10, 5]

/-- The function `brv13` reverses the low 13 bits of `y`. Bit i of `y`, for i < 13, becomes bit 12 - i of the result, and
higher bits of `y` are ignored. -/
def brv13 (y : ℕ) : ℕ := ∑ i ∈ range 13, if y.testBit i then 2 ^ (12 - i) else 0

/-- `regPoint` gives the point of the key table's position `x` in half `π`, as in section 3 of specs/aggregate-inner-proof.md. Write `x` as (k, y), and put p =
`prime π` and b = `brv13 y`. The point is `gen π` raised to the power
k + b ((p - 1) / 8192), in the integers modulo p. -/
def regPoint (π : Fin 2) (x : ℕ × ℕ) : ZMod (prime π) :=
  (gen π : ZMod (prime π)) ^ (x.1 + brv13 x.2 * ((prime π - 1) / 8192))

/-- `positions` is the set of the 2^22 positions (k, y) of the key table, with k < 512 and y < 8192. -/
def positions : Finset (ℕ × ℕ) := range 512 ×ˢ range 8192

/-- `Query` indexes the queries to the key table for a query count `t` and a cap exponent `capLog`. An element holds a
family `f` of at most `capLog` and an index below 2^f, where bit `f` of `t` is set. A family whose bit is clear has no
queries. -/
abbrev Query (t capLog : ℕ) : Type :=
  Σ f : Fin (capLog + 1), Fin (if t.testBit f then 2 ^ (f : ℕ) else 0)

/-- `queryAt` gives the position that the query of family `f` and index `y'` takes from a drawn word `wd`, as in section 5
of specs/aggregate-inner-proof.md. The first component is (wd >> 16) mod 512. The second is the bitwise OR of y' <<
(13 - f) and wd mod 2^(13 - f). -/
def queryAt (f y' wd : ℕ) : ℕ × ℕ := (wd >>> 16 % 512, y' <<< (13 - f) ||| wd % 2 ^ (13 - f))

/-- Claims the soundness of the queries to the key table, for `t` queries in families up to `capLog` ≤ 13, with one
uniform 64-bit word per query placed by `queryAt`. For any set `S` of the 2^22 positions, all queries land in `S` with
chance at most (|S| / 2^22)^`t`. For each half `π` and a non-zero polynomial `G` over `F π` of degree below `D`, all
queried points of `regPoint` are roots of `G` with chance at most ((`D` - 1) / 2^22)^`t`. This bounds the round of the
key table's queries in section 11 of specs/aggregate-inner-proof.md. -/
def QueriesStmt : Prop :=
  ∀ t capLog : ℕ, capLog ≤ 13 → t < 2 ^ (capLog + 1) →
    (∀ S ⊆ positions, chance {wd : Query t capLog → Fin (2 ^ 64) |
      ∀ j, queryAt j.1 j.2 (wd j) ∈ S} ≤ ((S.card : ℚ) / (8192 * 512)) ^ t) ∧
    ∀ (π : Fin 2) (D : ℕ) (G : (F π)[X]), G ≠ 0 → G.natDegree < D →
      chance {wd : Query t capLog → Fin (2 ^ 64) | ∀ j, G.eval (algebraMap (ZMod (prime π)) (F π)
        (regPoint π (queryAt j.1 j.2 (wd j)))) = 0} ≤ (((D : ℚ) - 1) / (8192 * 512)) ^ t

end Aggregate.Iop.Inner
