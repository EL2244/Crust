import Aggregate.Decoder.Statement.Count
import Aggregate.Outer.Statement.Fields
import Aggregate.Outer.Statement.RootSearch
open Aggregate.Iop.RootSearch

/-!
# The search for roots as a routine, with its field products counted

The field K has 2^e elements, so a sum is also a difference. A polynomial over K is the list of
its coefficients, the constant term first. A polynomial Q(X, Y) is the list of its rows, where row
j is the coefficient of Y^j. The routines of the first section see sums, tests of equality, 0 and
1 of K, and they ask for each product by mul. A definition there whose type is not Run makes no
product.

Only products are counted. By reading, and not proved here, the other work stays within the same
bound when lists are arrays with stored lengths: no loop runs over the elements of K, there is at
most one sum for each product, and a vertex takes on the order of B (M + B) + D tests and moves.
-/

open Polynomial

namespace Aggregate.Roots

open Aggregate.Counted Aggregate.Iop

section Routine

variable {K : Type} [Zero K] [One K] [Add K] [DecidableEq K]

/-! ## Polynomials in one variable -/

/-- Two lists joined place by place, where the longer list keeps its tail. -/
def join {α : Type} (f : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => f a b :: join f p q

/-- The sum of two polynomials. -/
def add (p q : List K) : List K := join (· + ·) p q

/-- The list without its zero coefficients at the top. -/
def trim (p : List K) : List K := p.foldr (fun a t => if t = [] ∧ a = 0 then [] else a :: t) []

/-- c p: one product for each coefficient. -/
def scale (c : K) (p : List K) : Run K (List K) := each (mul c) p

/-- p^2, in characteristic 2: one product for each coefficient. -/
def square : List K → Run K (List K)
  | [] => pure []
  | a :: p => do
      let s ← mul a a
      let r ← square p
      pure (s :: 0 :: r)

/-- The pair of a^(2^i) and a^(2^(i + 1) - 2). At i = e - 1 the second value is the inverse of a
non-zero a. Each step makes one squaring and one product. -/
def powers (a : K) : ℕ → Run K (K × K)
  | 0 => pure (a, 1)
  | i + 1 => do
      let x ← powers a i
      let s ← mul x.1 x.1
      let t ← mul x.2 s
      pure (s, t)

/-- A monic polynomial X^n + g is written in short form, as the list g of length n. The routine
returns the short form of the monic multiple of a trimmed, non-zero p. It makes one inverse, and
one product for each coefficient under the top. -/
def monic (e : ℕ) (p : List K) : Run K (List K) := do
  let x ← powers (p.getLastD 0) (e - 1)
  scale x.2 p.dropLast

/-- The quotient and the remainder of p by X^n + g, both as full lists. Each coefficient c of the
quotient costs the n products of c g. -/
def divide (g : List K) : List K → Run K (List K × List K)
  | [] => pure ([], [])
  | a :: p => do
      let d ← divide g p
      if d.2.length < g.length then pure ([], a :: d.2) else do
        let c := (a :: d.2).getD g.length 0
        let s ← scale c g
        pure (c :: d.1, add ((a :: d.2).take g.length) s)

/-- t^2 modulo X^n + g. -/
def squareMod (g t : List K) : Run K (List K) := do
  let s ← square t
  let d ← divide g s
  pure d.2

/-- t^(2^i) modulo X^n + g, by i squarings, for t of degree under n. -/
def frobenius (g : List K) : ℕ → List K → Run K (List K)
  | 0, t => pure t
  | i + 1, t => do
      let s ← squareMod g t
      frobenius g i s

/-- The sum of t^(2^j) over j from 0 to i, modulo X^n + g, by i squarings, for t of degree under n.
At t = b X and i = e - 1 this is the trace polynomial Tr(b X). -/
def trace (g : List K) : ℕ → List K → Run K (List K)
  | 0, t => pure t
  | i + 1, t => do
      let s ← squareMod g t
      let r ← trace g i s
      pure (add t r)

/-- Euclid's algorithm: the short form of the monic gcd of X^n + g and r. A remainder by the monic
multiple of r has fewer entries than the trimmed r, so the take drops nothing. It shows that the
second list shortens at each step. -/
def euclid (e : ℕ) (g r : List K) : Run K (List K) :=
  if trim r = [] then pure g else do
    let h ← monic e (trim r)
    let d ← divide h (g ++ [1])
    euclid e h (d.2.take ((trim r).length - 1))
termination_by r.length
decreasing_by
  have short : ∀ p : List K, (trim p).length ≤ p.length := fun p => by
    induction p with
    | nil => exact le_rfl
    | cons a p ih => simp only [trim, List.foldr_cons] at ih ⊢; split_ifs <;> simp; omega
  have := short r
  have := List.length_pos_iff.2 ‹¬ trim r = []›
  rw [List.length_take]; omega

/-- The roots of X^n + g, a product of distinct linear factors. Each b of the list parts it into
its gcd h with Tr(b X) and the quotient by h, whose top coefficient 1 is dropped. A factor X + c
gives the root c. A basis parts any two roots, so the list does not end before the factors are
linear. -/
def split (e : ℕ) : List K → List K → Run K (List K)
  | _, [] => pure []
  | _, [c] => pure [c]
  | [], _ => pure []
  | b :: bs, g => do
      let t ← trace g (e - 1) [0, b]
      let h ← euclid e g t
      let d ← divide h (g ++ [1])
      let l ← split e bs h
      let r ← split e bs d.1.dropLast
      pure (l ++ r)

/-- The roots in K of a non-zero f. Its monic multiple g is cut to its gcd with X^(2^e) + X, which
is then split by the elements bs of a basis. A non-zero constant has no root and costs nothing. -/
def roots (e : ℕ) (bs f : List K) : Run K (List K) :=
  if (trim f).length ≤ 1 then pure [] else do
    let g ← monic e (trim f)
    let x ← divide g [0, 1]
    let y ← frobenius g e x.2
    let h ← euclid e g (add y x.2)
    split e bs h

/-! ## Roth and Ruckenstein's search -/

/-- Q(X, Y + a), by Horner's rule in Y. -/
def translate (a : K) : List (List K) → Run K (List (List K))
  | [] => pure []
  | c :: Q => do
      let S ← translate a Q
      let T ← each (scale a) S
      pure (join add (c :: S) T)

/-- Q(X, X Y): row j moves up by j places. -/
def stretch : List (List K) → List (List K)
  | [] => []
  | c :: Q => c :: (stretch Q).map (0 :: ·)

/-- Q(0, Y). -/
def heads (Q : List (List K)) : List K := Q.map (·.headD 0)

/-- Q divided by X while X divides it and a coefficient is left. -/
def lower (Q : List (List K)) : List (List K) :=
  if Q.flatten ≠ [] ∧ ∀ a ∈ heads Q, a = 0 then lower (Q.map List.tail) else Q
termination_by Q.flatten.length
decreasing_by
  have short : ∀ P : List (List K), (P.map List.tail).flatten.length ≤ P.flatten.length ∧
      (P.flatten ≠ [] → (P.map List.tail).flatten.length < P.flatten.length) := fun P => by
    induction P with
    | nil => simp
    | cons c P ih =>
      cases c with
      | nil => simpa using ih
      | cons a c =>
        have := ih.1
        simp only [List.map_cons, List.tail_cons, List.flatten_cons, List.length_append, List.length_cons]
        omega
  simpa using (short Q).2 (And.left ‹_›)

/-- Q divided by the largest power of X that divides it. The division moves coefficients down, so
it makes no product. Each row is trimmed, so its length follows its degree. -/
def strip (Q : List (List K)) : List (List K) := (lower Q).map trim

/-- The children of a vertex, one for each root a of its Q(0, Y). -/
def children (e : ℕ) (bs : List K) (v : List K × List (List K)) :
    Run K (List (List K × List (List K))) := do
  let r ← roots e bs (heads v.2)
  each (fun a => do
    let T ← translate a v.2
    pure (v.1 ++ [a], strip (stretch T))) r

/-- The vertices at each depth, in the order in which the routine finds them. -/
def level (e : ℕ) (bs : List K) (Q : List (List K)) : ℕ → Run K (List (List K × List (List K)))
  | 0 => pure [([], strip Q)]
  | s + 1 => do
      let vs ← level e bs Q s
      let cs ← each (children e bs) vs
      pure cs.flatten

/-- The roots Y = p(X) of degree at most D, as lists of D + 1 coefficients: the paths at depth
D + 1 whose vertex has the root 0, that is a zero row 0. -/
def search (e : ℕ) (bs : List K) (D : ℕ) (Q : List (List K)) : Run K (List (List K)) := do
  let vs ← level e bs Q (D + 1)
  pure ((vs.filter fun v => ∀ a ∈ v.2.headD [], a = 0).map (·.1))

end Routine

/-! ## What the lists mean -/

section Meaning

variable {K : Type} [Field K]

/-- The polynomial in X and Y with these rows. -/
noncomputable def ofRows (Q : List (List K)) : K[X][X] :=
  ∑ j ∈ Finset.range Q.length, monomial j (ofPath (Q.getD j []))

/-- The rows of a polynomial in X and Y. -/
noncomputable def rows (Q : K[X][X]) : List (List K) :=
  (List.range (Q.natDegree + 1)).map fun j =>
    (List.range ((Q.coeff j).natDegree + 1)).map (Q.coeff j).coeff

end Meaning

/-! ## Counts -/

/-- A bound on the products for the roots of one f of degree n. A constant costs nothing. For
n ≥ 1 each term is rounded up to a multiple of n^2. The summands stand for, in order:
* 2 e: the inverse of the top coefficient, 2 (e - 1) products;
* 1: the monic multiple g, n products;
* 1: X modulo g, at most one product;
* 2 e: e squarings of at most n products, each with a reduction of at most n^2 products;
* 2 e + 2: the gcd with X^(2^e) + X, at most 2 e n products for inverses and 2 n^2 for scalings
  and divisions;
* e * (3 (e + 1)): e rounds of splitting. A factor of degree d ≥ 2 takes at most e (d^2 + d)
  products for its trace, 2 e d + 2 d^2 for its gcd and d^2 for its quotient, so at most
  3 (e + 1) d^2 in all. The degrees d of one round sum to n at most. -/
def rootsBound (e n : ℕ) : ℕ := (2 * e + 1 + 1 + 2 * e + (2 * e + 2) + e * (3 * (e + 1))) * n ^ 2

/-- A bound on the products of one substitution Q(X, X Y + a): at most B (B + 1) / 2 rows of at
most M coefficients are multiplied by a. -/
def shiftBound (B M : ℕ) : ℕ := B * (B + 1) / 2 * M

/-- A bound on the products of the search. Each of the depths 0 to D finds the roots of polynomials whose
degrees sum to B at most, and makes at most B substitutions. -/
def searchBound (e D B M : ℕ) : ℕ := (D + 1) * (rootsBound e B + B * shiftBound B M)

/-- The cost of each step, in any structure with a product. A remainder by X^n + g and a gcd with
it have at most n entries. -/
def StepsStmt : Prop :=
  ∀ (K : Type) [Zero K] [One K] [Add K] [Mul K] [DecidableEq K] (e i : ℕ) (g p bs : List K) (a : K),
    let n := g.length
    (scale a p).cost = p.length ∧ (square p).cost = p.length ∧ (powers a i).cost = 2 * i ∧
    (monic e p).cost = 2 * (e - 1) + (p.length - 1) ∧
    (divide g p).cost = (p.length - n) * n ∧ (divide g p).val.2.length ≤ n ∧
    (p.length ≤ n → (squareMod g p).cost ≤ n ^ 2 + n ∧ (frobenius g i p).cost ≤ i * (n ^ 2 + n) ∧
      (trace g i p).cost ≤ i * (n ^ 2 + n) ∧
      (euclid e g p).cost ≤ 2 * e * n + 2 * n ^ 2 ∧ (euclid e g p).val.length ≤ n) ∧
    (split e bs g).cost ≤ bs.length * (3 * (e + 1)) * n ^ 2 ∧
    ∀ (B M : ℕ) (Q : List (List K)), Q.length ≤ B + 1 → (∀ c ∈ Q, c.length ≤ M) →
      (translate a Q).cost ≤ shiftBound B M

/-! ## Statements -/

/-- **The roots of f.** With a basis of K over the field of two elements, the routine lists each
root of a non-zero f once, within rootsBound. -/
def RootsStmt : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod 2) K] (e : ℕ)
    (β : Module.Basis (Fin e) (ZMod 2) K) (f : List K), ofPath f ≠ 0 →
    let r := roots e (List.ofFn β) f
    r.val.Nodup ∧ r.val.toFinset = (ofPath f).roots.toFinset ∧
      r.cost ≤ rootsBound e (ofPath f).natDegree

/-- **The search.** For a non-zero Q the routine lists each root Y = p(X) of degree at most D once,
by its D + 1 coefficients. If Q has at most B + 1 rows and each monomial X^i Y^j has i + D j < M,
then it makes at most searchBound products. -/
def SearchStmt : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod 2) K] (e : ℕ)
    (β : Module.Basis (Fin e) (ZMod 2) K) (D : ℕ) (Q : List (List K)), ofRows Q ≠ 0 →
    let r := search e (List.ofFn β) D Q
    (∀ p ∈ r.val, p.length = D + 1) ∧ (r.val.map ofPath).Nodup ∧
    (r.val.map ofPath).toFinset = (ofRows Q).roots.toFinset.filter (·.natDegree ≤ D) ∧
    ∀ B M, Q.length ≤ B + 1 → Weighted D M (ofRows Q) → r.cost ≤ searchBound e D B M

/-- **Padding does not change the list.** For a non-zero Q the list that the search returns, with
its order, depends on the polynomial alone. -/
def SameStmt : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (e : ℕ) (bs : List K) (D : ℕ) (Q Q' : List (List K)),
    ofRows Q = ofRows Q' → ofRows Q ≠ 0 → (search e bs D Q).val = (search e bs D Q').val

/-- **The search in the field of 2^64 elements.** On the rows of a non-zero Q it lists each root of
degree at most D once. If Q has degree at most B in Y and each monomial X^i Y^j has i + D j < M,
then it makes at most (D + 1) B (B + 1)^2 (M + 4097) products. This is the term for the search in
the decoder's count of products. -/
def PinnedStmt : Prop :=
  ∀ [DecidableEq Fields.K] (D : ℕ) (Q : Fields.K[X][X]), Q ≠ 0 →
    let r := search 64 (List.ofFn Fields.β) D (rows Q)
    (∀ p ∈ r.val, p.length = D + 1) ∧ (r.val.map ofPath).Nodup ∧
    (r.val.map ofPath).toFinset = Q.roots.toFinset.filter (·.natDegree ≤ D) ∧
    ∀ B M, Q.natDegree ≤ B → Weighted D M Q →
      r.cost ≤ searchBound 64 D B M ∧ searchBound 64 D B M ≤ (D + 1) * B * (B + 1) ^ 2 * (M + 4097)

end Aggregate.Roots
