import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Outer.Statement.Rounds
/-! # Terms for what the rows of the gadgets force

This module defines the terms for saying what the gadgets of the outer circuit force, for the circuit that section 5 of specs/aggregate-proof-system.md
describes. `Laws` fixes the facts about limbs, words, XOR and AND that the gadgets use beyond `Model`,
and these facts give characteristic 2, so addition is also subtraction. Helper definitions read linear forms under the
words `σ`: entries of lists, membership in `K`, words, tables, bit spellings, selectors, weighted sums, the inputs of
`horner` (`Hx.val`)
and a twisted Horner sum
(`twisted`). -/

open Finset

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R]

/-- `Laws` collects the facts about the fields that the gadgets use beyond `Model`. `limbK` puts each limb `lb c l` with l
< 4 in the image of `K`, `limbSum` says that `c` is the sum of these four limbs times `X.O.y l`, and `yPow` says that
`X.O.y i` is the i-th power of `X.O.y 1` for i < 4. On numbers below 2^64, `X.wd` turns XOR into addition (`wdXor`),
is injective (`wdInj`), reaches all of `K` (`wdOnto`) and turns bitwise AND into `X.band` (`band`). -/
structure Laws (X : Model K R) (lb : R → ℕ → R) : Prop where
  limbK : ∀ c, ∀ l < 4, ∃ k, lb c l = algebraMap K R k
  limbSum : ∀ c, ∑ l ∈ range 4, lb c l * X.O.y l = c
  yPow : ∀ i < 4, X.O.y i = X.O.y 1 ^ i
  wdXor : ∀ a < 2 ^ 64, ∀ b < 2 ^ 64, X.wd (a ^^^ b) = X.wd a + X.wd b
  wdInj : Set.InjOn X.wd (Set.Iio (2 ^ 64))
  wdOnto : ∀ k, ∃ n < 2 ^ 64, X.wd n = k
  band : ∀ a < 2 ^ 64, ∀ b < 2 ^ 64, X.band (X.wd a) (X.wd b) = X.wd (a &&& b)

variable (X : Model K R) (σ : ℕ → K)

/-- `evs σ l i` is the value under the words `σ` of entry `i` of the list of linear forms `l`. Past the end of the list it
is the value of the empty form, which is zero. -/
def evs (l : List (Lc R)) (i : ℕ) : R := ev σ (l.getD i [])

/-- The form `a` takes, under the words `σ`, a value in the image of `K`, that is, one word. -/
def InK (a : Lc R) : Prop := ∃ k, ev σ a = algebraMap K R k

/-- The number `n` lies below 2^64, and the form `a` takes, under `σ`, the value of the word `X.wd n`. -/
def Holds (a : Lc R) (n : ℕ) : Prop := n < 2 ^ 64 ∧ ev σ a = algebraMap K R (X.wd n)

/-- The list of forms `t` has exactly `n` entries, and entry `i` takes the value `f i` for each `i < n`. -/
def Tab (t : List (Lc R)) (n : ℕ) (f : ℕ → R) : Prop := t.length = n ∧ ∀ i < n, evs σ t i = f i

/-- The list `b` has `e` entries, and entry `i` takes the value 1 if bit `i` of `n` is set and 0 otherwise. So `b` holds
the `e` low bits of `n`, lowest first. -/
def Spells (b : List (Lc R)) (e n : ℕ) : Prop := Tab σ b e fun i => if n.testBit i then 1 else 0

/-- The list `sel` selects the index `n` among 2^e. If `e > 3`, it has 2^e entries, which are 1 at `n` and 0 elsewhere.
Otherwise it has 2^e - 1 entries, and entry `s` is 1 exactly if every bit set in `s + 1` is also set in `n`, so it
lists the products of the bits of `n`. -/
def Sel (sel : List (Lc R)) (e n : ℕ) : Prop :=
  if 3 < e then Tab σ sel (2 ^ e) fun i => if i = n then 1 else 0
  else Tab σ sel (2 ^ e - 1) fun s => if (s + 1) &&& n = s + 1 then 1 else 0

/-- The sum of the values of the forms `xs`, each times the word `X.wd k` for the matching number `k` of `ks`. Pairs are
taken in order, and the longer list is cut to the length of the shorter. -/
def comb (xs : List (Lc R)) (ks : List ℕ) : R :=
  (List.zipWith (fun x k => ev σ x * algebraMap K R (X.wd k)) xs ks).sum

/-- The value under `σ` of an input of `horner`: a form `lin v` gives the value of `v`, and `prod a b` the product of the
values of `a` and `b`. -/
def Hx.val : Hx R → R
  | .lin v => ev σ v
  | .prod a b => ev σ a * ev σ b

/-- A twisted Horner sum of the 64 values `x 0` to `x 63`. Starting from `x 63`, each step `i` from 62 down to 0 replaces
the accumulator `acc` by `g (i / step) * acc ^ 2 + x i`. So the result is x 0 + g 0 (x 1 + ...)^2, and each challenge
serves `step` consecutive steps. -/
def twisted (step : ℕ) (g x : ℕ → R) : R :=
  (List.range 63).reverse.foldl (fun acc i => g (i / step) * acc ^ 2 + x i) (x 63)

end Aggregate.Iop.Fidelity
