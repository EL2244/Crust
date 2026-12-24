import Mathlib
/-! # Root search for the extractor

This module defines the Roth and Ruckenstein search for the roots p(X) of a bivariate polynomial Q(X, Y), together
with the trace polynomials that split a univariate polynomial over a field of 2^e elements by gcds. The extractor uses
these steps when it list-decodes level 0 of the outer proof's opening (section 9 of specs/aggregate-proof-system.md).
A value `Q : K[X][X]` is a polynomial in Y whose coefficients are polynomials in X, so `Q.coeff j` is the coefficient
of Y^j and `Q.eval p` is Q(X, p(X)). The statements record the properties of the search, of the gcds and of the trace
polynomials that the extractor relies on. -/

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.RootSearch

variable {K : Type} [Field K]

/-- The polynomial Q(0, Y) in Y over `K`. It sets X to 0 in every coefficient of `Q`. -/
noncomputable def atZero (Q : K[X][X]) : K[X] := Q.map (evalRingHom 0)

/-- The polynomial `Q` with every coefficient divided by X^k. Here k is the multiplicity of X as a factor of `Q`. -/
noncomputable def strip (Q : K[X][X]) : K[X][X] :=
  ∑ j ∈ Q.support, monomial j (Q.coeff j /ₘ X ^ multiplicity (C X : K[X][X]) Q)

/-- The substitution Q(X, X Y + a) for an element `a` of `K`. -/
noncomputable def shifted (Q : K[X][X]) (a : K) : K[X][X] := Q.comp (C X * X + C (C a))

/-- The vertices of the search tree at each depth. A vertex holds its path of chosen coefficients and its polynomial.
Depth 0 holds the empty path with `strip Q`, and each vertex has one child for each distinct root a of its `atZero`:
the path extended by a, with `strip` of `shifted` by a. -/
noncomputable def level (Q : K[X][X]) : ℕ → Finset (List K × K[X][X])
  | 0 => {([], strip Q)}
  | s + 1 => (level Q s).biUnion fun v =>
      (atZero v.2).roots.toFinset.image fun a => (v.1 ++ [a], strip (shifted v.2 a))

/-- The polynomial in X whose coefficients are the entries of the path `l`, the first entry as the constant term. -/
noncomputable def ofPath (l : List K) : K[X] := ∑ j ∈ range l.length, monomial j (l.getD j 0)

/-- Every monomial X^i Y^j of `Q` with a non-zero coefficient has i + w j < M. -/
def Weighted (w M : ℕ) (Q : K[X][X]) : Prop := ∀ i j, (Q.coeff j).coeff i ≠ 0 → i + w * j < M

/-- For every field and every non-zero `Q`, `Q` equals X^k times `strip Q` for some k. The polynomial `atZero (strip Q)`
is non-zero. Every vertex of `level Q` at every depth has a non-zero `atZero`. -/
def StripStmt : Prop :=
  ∀ (K : Type) [Field K] (Q : K[X][X]), Q ≠ 0 →
    (∃ k, Q = C (X ^ k) * strip Q) ∧ atZero (strip Q) ≠ 0 ∧ ∀ s, ∀ v ∈ level Q s, atZero v.2 ≠ 0

/-- Let `Q` be non-zero. For every root p of `Q` and every depth s, some vertex at depth s has as its path the first s
coefficients of p. For every D, a polynomial p has degree at most D and is a root of `Q` exactly if some vertex at
depth D + 1 has `ofPath` of its path equal to p and a polynomial that vanishes at Y = 0. -/
def FindsStmt : Prop :=
  ∀ (K : Type) [Field K] (Q : K[X][X]), Q ≠ 0 →
    (∀ p s, Q.eval p = 0 → ∃ v ∈ level Q s, v.1 = (List.range s).map p.coeff) ∧
    ∀ D p, (p.natDegree ≤ D ∧ Q.eval p = 0) ↔
      ∃ v ∈ level Q (D + 1), ofPath v.1 = p ∧ v.2.eval 0 = 0

/-- If `atZero Q` is non-zero, then for each a the degree of `atZero (strip (shifted Q a))` is at most the multiplicity of
a as a root of `atZero Q`. If `Q` is non-zero with degree in Y at most B, then at each depth s the degrees of `atZero`
over the vertices sum to at most B. Under the same hypotheses, depth s + 1 has at most B vertices. -/
def WidthStmt : Prop :=
  ∀ (K : Type) [Field K] (Q : K[X][X]),
    (atZero Q ≠ 0 → ∀ a,
      (atZero (strip (shifted Q a))).natDegree ≤ (atZero Q).rootMultiplicity a) ∧
    ∀ B s, Q ≠ 0 → Q.natDegree ≤ B →
      ∑ v ∈ level Q s, (atZero v.2).natDegree ≤ B ∧ (level Q (s + 1)).card ≤ B

/-- Take a vertex at depth s of the search on `Q`. If `Q` has degree in Y at most B, then so do the vertex's polynomial
and each of its `shifted` forms. If `Q` is `Weighted` at weight D under M and s is at most D, then the vertex's
polynomial is `Weighted` at weight D - s under M, and each of its coefficients has degree below M. If moreover s < D,
each coefficient of each of its `shifted` forms has degree below M. -/
def SizeStmt : Prop :=
  ∀ (K : Type) [Field K] (Q : K[X][X]) (B D M s : ℕ), ∀ v ∈ level Q s,
    (Q.natDegree ≤ B → v.2.natDegree ≤ B ∧ ∀ a, (shifted v.2 a).natDegree ≤ B) ∧
    (Weighted D M Q → s ≤ D → Weighted (D - s) M v.2 ∧ (∀ j, (v.2.coeff j).degree < M) ∧
      (s < D → ∀ a j, ((shifted v.2 a).coeff j).degree < M))

/-- The trace polynomial Tr(b Y), the sum over i < e of (b Y)^(2^i), for a field of 2^e elements. -/
noncomputable def trPoly (e : ℕ) (b : K) : K[X] := ∑ i ∈ range e, (C b * X) ^ 2 ^ i

/-- The product of Y + a over the elements a of the set `S`. -/
noncomputable def linear (S : Finset K) : K[X] := ∏ a ∈ S, (X + C a)

/-- Let `K` have characteristic 2 and 2^e elements. Then gcd(f, Y^(2^e) + Y) equals, up to a non-zero constant, the
product of Y + a over the distinct roots a of f. For every set `S` and every b, gcd(`linear S`, Tr(b Y)) equals, up to
a non-zero constant, the product of Y + a over the elements a of `S` at which Tr(b Y) vanishes. -/
def GcdStmt : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (e : ℕ) (f : K[X]), Fintype.card K = 2 ^ e →
    Associated (EuclideanDomain.gcd f (X ^ 2 ^ e + X)) (linear (univ.filter fun a => f.eval a = 0)) ∧
    ∀ (S : Finset K) (b : K), Associated (EuclideanDomain.gcd (linear S) (trPoly e b))
      (linear (S.filter fun a => (trPoly e b).eval a = 0))

/-- Let `K` have 2^e elements. For all b and a, Tr(b Y) at a equals the trace of b a over GF(2), so it is 0 or 1. For
every basis of `K` over GF(2) and any two distinct elements, some basis element b gives Tr(b Y) different values at
the two. -/
def TraceStmt : Prop :=
  ∀ (K ι : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] (e : ℕ), Fintype.card K = 2 ^ e →
    (∀ b a : K, (trPoly e b).eval a = algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (b * a)) ∧
      ((trPoly e b).eval a = 0 ∨ (trPoly e b).eval a = 1)) ∧
    ∀ (β : Module.Basis ι (ZMod 2) K) (a a' : K), a ≠ a' →
      ∃ i, (trPoly e (β i)).eval a ≠ (trPoly e (β i)).eval a'

end Aggregate.Iop.RootSearch
