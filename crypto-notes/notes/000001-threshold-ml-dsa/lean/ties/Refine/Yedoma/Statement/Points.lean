import Refine.Yedoma.Statement.Key
import Refine.Yedoma.Statement.Layout
import ExactSeeds.Statement.Circuits
import Mathlib.LinearAlgebra.Lagrange
/-! # What a preparer computes on its points

The local arithmetic of section 5 of specs/yedoma.md. A function gives none where it would read past a list or a number that
is no residue. -/
noncomputable section
namespace Refine.Yedoma.Points
open Aeneas Aeneas.Std Rust Classical
open Common (q Fq)
open Fips204 (Rq ntt intt matrixVectorNTT)
open Refine.SeedEngine (bit)
open _root_.ExactSeeds (Fp)

def Under (m : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < m
/-- The value a, if p holds. -/
def given {α : Type} (p : Prop) (a : α) : Option α := if p then some a else none
/-- A value that may be missing, as a step. -/
def may {σ α : Type} (o : Option α) : Does σ α := fun s => o.map (·, s)

/-! ## Residues modulo q -/
/-- The matrix in the form of FIPS 204. -/
abbrev Matrix := Vector (Vector Rq 5) 6
/-- -16 A v for the vector v with these two parts. -/
def times (A : Matrix) (kept fresh : List ℕ) : Option (List ℕ) := given (Residues q 768 kept ∧ Residues q 512 fresh)
  (((matrixVectorNTT A ((polys 5 (kept ++ fresh)).map ntt)).map intt).toList.flatMap fun w => w.toList.map fun x => (-16 * x).val)
/-- a + c b on the lanes of a. -/
def plus (a : List ℕ) (c : ℕ) (b : List ℕ) : Option (List ℕ) :=
  given (a.length ≤ b.length ∧ Under q a ∧ Under q b ∧ c < q) (List.zipWith (fun x y => (x + y * c) % q) a b)
/-- For each place the value of its line plus c times its shift, or 0 if it has no line. -/
def gathered (source lines shifts : List ℕ) (c : ℕ) : Option (List ℕ) := do
  given (shifts.length = lines.length ∧ Under q source ∧ Under q shifts ∧ c ≤ 1) ()
  (lines.zip shifts).mapM fun x => if x.1 = noLane then some 0 else source[x.1]?.map fun v => (v + x.2 * c) % q
/-- Entry i of x goes to place at i, for all i in turn. -/
def spread (x : List ℕ) (place : ℕ → ℕ) : Option (List ℕ) := given (∀ i < x.length, place i < x.length)
  ((List.range x.length).foldl (fun out i => out.set (place i) x[i]!) (.replicate x.length noLane))
/-- Puts x + (q - 1) / 2 less the old value at place n, for each of the 1,536 places. -/
def subtract (x : List ℕ) (place : ℕ → ℕ) (form : List ℕ) : Option (List ℕ) :=
  given (Residues q 1536 x ∧ Under q form ∧ ∀ n < 1536, place n < form.length)
    ((List.range 1536).foldl (fun out n => out.set (place n) ((x[n]! + q / 2 + q - out[place n]!) % q)) form)
/-- The numbers of the set of leaders in the rounding. -/
def lastWords (k : Code) (own : List ℕ) : Option (List ℕ) :=
  given (Under q own) (own.map fun x => k.lastWord ((x + q / 2 + q - k.roundingConstant) % q))
def less (x : List ℕ) (c : ℕ) : Option (List ℕ) := given (Under q x ∧ c < q) (x.map fun a => (a + q - c) % q)

/-- The term of a sender of gates with the weight L: -L μ, plus its numbers if it leads. -/
abbrev term (mu : List ℕ) (L : Fq) (leads : Bool) (own : List ℕ) : Option (List ℕ) := plus (mu.map (· * (-L).val % q)) leads.toNat own

/-! ## Residues modulo p -/
/-- A digit: the sum v of its line plus k_p less the opened part of the fold. -/
abbrev digitOf (k : Code) (v part : ℕ) : ℕ := (v + (k.shortConstant + 2 * 1021 - part) % 1021) % 1021
/-- Row k holds the coefficients of the polynomial with the value 1 at k and zeros at the other numbers under size. -/
def lagrange (size : ℕ) : List (List ℕ) := (List.range size).map fun k =>
  (List.range size).map fun i => ((Lagrange.basis (Finset.range size) (fun j => (j : Fp)) k).coeff i).val
/-- The points of a polynomial in V on n lanes, from its coefficients and the points of V, V², ... -/
def evaluate (powers : List (List ℕ)) (weights : List ℕ) (n : ℕ) : Option (List ℕ) :=
  given (powers.length < weights.length ∧ weights.length ≤ 64 ∧ Under 1021 weights ∧ ∀ v ∈ powers, n ≤ v.length ∧ Under 1021 v)
    ((List.range n).map fun l => (weights[0]! + ∑ i ∈ Finset.range powers.length, (powers[i]!)[l]! * weights[i + 1]!) % 1021)
/-- The entries k xor θ, for k under size, of one lane among count. -/
def entries (table : List ℕ) (theta lane count size : ℕ) : Option (List ℕ) :=
  (List.range size).mapM fun k => table[(k ^^^ theta) * count + lane]?

/-! ## Bits -/
/-- The lanes that got a line. -/
def having (l : List ℕ) : List U64 := packed (upTo l.length 64) fun i => i < l.length ∧ l[i]! ≠ noLane
/-- Lane i in plane c of a vector with m planes. -/
def planeBit (m : ℕ) (v : List U64) (c i : ℕ) : Bool := bit v (64 * (c * (v.length / m)) + i)
/-- The vector with m planes of n lanes whose lane i in plane c is f c i. -/
def planar (m n : ℕ) (f : ℕ → ℕ → Bool) : List U64 :=
  let w := 64 * upTo n 64
  packed (m * upTo n 64) fun i => i % w < n ∧ f (i / w) (i % w)
/-- From each vector in turn the count lanes from first on, step apart. -/
def strided (m : ℕ) (all : List (List U64)) (first step count : ℕ) : Option (List U64) :=
  given (0 < m ∧ m ≤ 8 ∧ all.length * count < lanes ∧ ∀ v ∈ all, ∀ i < count, first + i * step < 64 * (v.length / m))
    (planar m (count * all.length) fun c t => planeBit m all[t / count]! c (first + t % count * step))

end Refine.Yedoma.Points
