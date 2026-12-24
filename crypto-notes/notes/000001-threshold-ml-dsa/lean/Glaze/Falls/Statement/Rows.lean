import Adaptive.Statement.Views

/-!
# Rows and covers whose missing leaf is written at the fall

This is the second of two parts (late pads, then rows) on the lasting key under falls. A prover commits toward a verifier on punctured leaves.
Each column has one leaf for each digit, the verifier lacks the leaf at its own digit, and each leaf gives one residue to
each row and cover. The claim says that a simulator can answer for a standing prover with no value of a fresh row. It learns
the sum of each polynomial that opens, and it learns the values when the prover falls. Then it writes the missing leaves.

What the model takes and leaves.
* A *pair* is a prover and a verifier. Digits are fixed, and the environment may read them and all leaves but the missing
  ones at any time. So the verifier may be corrupt from the start, and keys are real. The event that a query holds a missing leaf of a standing prover is outside.
* Residues are uniform. Streams, rejection, trees and the writing of bytes at a fall are outside.
* A hash is read as the list of sums on which it is made, and the environment sees this list.
* A row or cover is committed once, and a cover opens once. Weights on rows that are not yet committed count as zero.
* Lasting rows are real. An opening names their weighted sum `L` and its tags `T`, and the simulator gets the keys `Δ L(c) - T(c)`.
  No claim says that these hide `L`.
* Pairs and digits are fixed before the run. Pairs that are indexed by digits serve for a verifier that picks them later.
* The environment picks each value, sum, weight and fall after all that it has seen.
* The premise `Fits` on the points says that a cover with a given sum exists (`CoverClaim`). The points of the specification meet it.
-/

noncomputable section

namespace Glaze.Falls.Rows

open Finset Polynomial Adaptive
open scoped Classical

/-- The public numbers: `k` points, `2k - 2` first columns and `d + 1` more, digits as field elements, the prover of each
pair, and the digit of its verifier in each column. -/
structure Setting (N : ℕ) (F Pair Digit : Type) where
  k : ℕ
  d : ℕ
  pt : Fin k → F
  first : Fin (2 * k - 2) → F
  rest : Fin (d + 1) → F
  ι : Digit → F
  prover : Pair → Fin N
  Δ : Pair → Fin (2 * k - 2) ⊕ Fin (d + 1) → Digit

variable {N : ℕ} {F Pair Digit Row Cover : Type} [Field F] (s : Setting N F Pair Digit)

namespace Setting

/-- The `2k - 1 + d` columns. -/
abbrev Col : Type := Fin (2 * s.k - 2) ⊕ Fin (s.d + 1)
/-- The place of a column. -/
def col : s.Col → F := Sum.elim s.first s.rest
/-- The sum of a polynomial over the points. -/
def total (f : F[X]) : F := ∑ p, f.eval (s.pt p)
/-- The polynomial that vanishes at the first columns. -/
def zero : F[X] := Lagrange.nodal univ s.first
/-- The first columns differ, and the polynomial that vanishes there has a sum other than zero. -/
def Fits : Prop := Function.Injective s.first ∧ s.total s.zero ≠ 0
/-- The cover with the values `u` at the first columns and the sum `σ`. -/
def cover (u : Fin (2 * s.k - 2) → F) (σ : F) : F[X] :=
  Lagrange.interpolate univ s.first u + C ((σ - s.total (Lagrange.interpolate univ s.first u)) / s.total s.zero) * s.zero

end Setting

/-- **Covers.** A cover is the one polynomial of degree below `2k - 1` with its values at the first columns and its sum. -/
def CoverClaim : Prop :=
  ∀ (N : ℕ) (F Pair Digit : Type) [Field F] (s : Setting N F Pair Digit), s.Fits → ∀ (u : Fin (2 * s.k - 2) → F) (σ : F) (M : F[X]),
    M = s.cover u σ ↔ M.degree < (2 * s.k - 1 : ℕ) ∧ (∀ c, M.eval (s.first c) = u c) ∧ s.total M = σ

/-- The residues of all leaves, for each pair, row or cover, column and leaf. -/
abbrev Tape (Row Cover : Type) : Type := Pair → Row ⊕ Cover → s.Col → Digit → F

/-- Read the leaves that a verifier holds, commit to a row or to a cover with a given sum, open under a cover, or fall. -/
inductive Act (Row Cover : Type)
  | look (p : Pair)
  | row (p : Pair) (r : Row) (f : degreeLT F s.k)
  | cover (p : Pair) (m : Cover) (σ : F)
  | opens (p : Pair) (m : Cover) (W : Row → degreeLT F s.k) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F)
  | fall (j : Fin N)

/-- Nothing, leaves, differences, or a handed polynomial with the sums under its hash. -/
inductive Out (Row Cover : Type)
  | nothing
  | leaves (e : Tape s Row Cover)
  | sent (diff : s.Col → F)
  | opened (R : F[X]) (sums : s.Col → F)

/-- Who fell, the rows, the sums of covers, and for each cover that opened its weights and the part of lasting rows. -/
structure Book (s : Setting N F Pair Digit) (Row Cover : Type) where
  fallen : Finset (Fin N)
  rows : Pair → Row → Option F[X]
  covers : Pair → Cover → Option F
  opened : Pair → Cover → Option ((Row → F[X]) × F[X])

variable {s}

/-- A fallen prover acts no more. A row or cover is committed once, and a committed cover opens once. -/
def Book.Takes (b : Book s Row Cover) : Act s Row Cover → Prop
  | .look _ => True
  | .row p r _ => s.prover p ∉ b.fallen ∧ b.rows p r = none
  | .cover p m _ => s.prover p ∉ b.fallen ∧ b.covers p m = none
  | .opens p m _ _ _ => s.prover p ∉ b.fallen ∧ b.covers p m ≠ none ∧ b.opened p m = none
  | .fall j => j ∉ b.fallen

/-- The weights on committed rows. -/
def Book.weights (b : Book s Row Cover) (p : Pair) (W : Row → degreeLT F s.k) : Row → F[X] :=
  fun r => if b.rows p r = none then 0 else W r

/-- The book after a list of acts. -/
def book : List (Act s Row Cover) → Book s Row Cover
  | [] => ⟨∅, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩
  | a :: as =>
    let b := book as
    if b.Takes a then
      match a with
      | .look _ => b
      | .row p r f => { b with rows := fun q x => if q = p ∧ x = r then some f else b.rows q x }
      | .cover p m σ => { b with covers := fun q x => if q = p ∧ x = m then some σ else b.covers q x }
      | .opens p m W L _ => { b with opened := fun q x => if q = p ∧ x = m then some (b.weights p W, L) else b.opened q x }
      | .fall j => { b with fallen := insert j b.fallen }
    else b

variable [Fintype Digit] [Fintype Row]

/-- The weighted rows of a pair, with the part of lasting rows. -/
def Book.weighted (b : Book s Row Cover) (p : Pair) (W : Row → F[X]) (L : F[X]) : F[X] :=
  ∑ r, W r * (b.rows p r).getD 0 + L

/-- The leaves that the verifier of `p` holds, and zero elsewhere. -/
def held (t : Tape s Row Cover) (p : Pair) : Tape s Row Cover :=
  fun q i c x => if q = p ∧ x ≠ s.Δ p c then t q i c x else 0

/-- All leaves of the pairs of the prover `j`, and zero elsewhere. -/
def own (t : Tape s Row Cover) (j : Fin N) : Tape s Row Cover := fun p => if s.prover p = j then t p else 0

/-- The real prover. It forms `u` as the sum of the residues and a tag as their sum weighted by the digits. -/
def real : System (Act s Row Cover) (Out s Row Cover) (Tape s Row Cover) := fun as a t =>
  let b := book as
  let u := fun p i c => ∑ x, t p i c x
  let tag := fun p i c => ∑ x, s.ι x * t p i c x
  let M := fun p m σ => s.cover (fun c => u p (.inr m) (.inl c)) σ
  if b.Takes a then
    match a with
    | .look p => .leaves (held t p)
    | .row p r f => .sent fun c => f.1.eval (s.col c) - u p (.inl r) c
    | .cover p m σ => .sent fun c => (M p m σ).eval (s.col c) - u p (.inr m) c
    | .opens p m W L T => .opened (M p m ((b.covers p m).getD 0) + b.weighted p (b.weights p W) L)
        fun c => tag p (.inr m) c + ∑ r, (b.weights p W r).eval (s.col c) * tag p (.inl r) c + T c
    | .fall j => .leaves (own t j)
  else .nothing

/-- What the simulator is told: who acts on what, at an opening the weights, the sum of the handed polynomial and the keys
on lasting rows, and at a fall the book of this prover. -/
inductive Leak (s : Setting N F Pair Digit) (Row Cover : Type)
  | nothing
  | look (p : Pair)
  | row (p : Pair) (r : Row)
  | cover (p : Pair) (m : Cover)
  | opens (p : Pair) (m : Cover) (W : Row → F[X]) (sum : F) (keys : s.Col → F)
  | fall (j : Fin N) (b : Book s Row Cover)

/-- The entries of a book on the pairs of the prover `j`. -/
def Book.of (b : Book s Row Cover) (j : Fin N) : Book s Row Cover :=
  ⟨∅, fun p => if s.prover p = j then b.rows p else fun _ => none, fun p => if s.prover p = j then b.covers p else fun _ => none,
    fun p => if s.prover p = j then b.opened p else fun _ => none⟩

/-- The functionality, the only reader of values. -/
def leak (as : List (Act s Row Cover)) (a : Act s Row Cover) : Leak s Row Cover :=
  let b := book as
  if b.Takes a then
    match a with
    | .look p => .look p
    | .row p r _ => .row p r
    | .cover p m _ => .cover p m
    | .opens p m W L T => .opens p m (b.weights p W) ((b.covers p m).getD 0 + s.total (b.weighted p (b.weights p W) L))
        fun c => s.ι (s.Δ p c) * L.1.eval (s.col c) - T c
    | .fall j => .fall j (b.of j)
  else .nothing

/-- All leaks of a list of acts. -/
def leaks : List (Act s Row Cover) → List (Leak s Row Cover)
  | [] => []
  | a :: as => leak as a :: leaks as

/-- The sum that was told when a cover opened. -/
def told : List (Leak s Row Cover) → Pair → Cover → Option F
  | [], _, _ => none
  | .opens q x _ σ _ :: ls, p, m => if q = p ∧ x = m then some σ else told ls p m
  | _ :: ls, p, m => told ls p m

/-- The simulator reads the places of the missing leaves as free coins. They are the differences that it sends, but at the
first columns of a cover, where no difference is sent. -/
def diff (t : Tape s Row Cover) (p : Pair) : Row ⊕ Cover → s.Col → F
  | .inr _, .inl _ => 0
  | i, c => t p i c (s.Δ p c)

/-- The coins at the first columns of a cover give a uniform polynomial with the sum `σ`. -/
def drawn (t : Tape s Row Cover) (p : Pair) (m : Cover) (σ : F) : F[X] :=
  s.cover (fun c => t p (.inr m) (.inl c) (s.Δ p (.inl c))) σ

/-- The key of the verifier, from the leaves that it holds and the difference. -/
def key (t : Tape s Row Cover) (p : Pair) (i : Row ⊕ Cover) (c : s.Col) : F :=
  ∑ x ∈ univ.erase (s.Δ p c), (s.ι (s.Δ p c) - s.ι x) * t p i c x + s.ι (s.Δ p c) * diff t p i c

/-- The polynomial of a committed row or cover at the fall. A cover that opened is its handed polynomial less the weighted rows. -/
def value (t : Tape s Row Cover) (b : Book s Row Cover) (sums : Pair → Cover → Option F) (p : Pair) : Row ⊕ Cover → Option F[X]
  | .inl r => b.rows p r
  | .inr m => (b.covers p m).map fun σ => match b.opened p m with
    | none => drawn t p m σ
    | some o => drawn t p m ((sums p m).getD 0) - b.weighted p o.1 o.2

/-- The missing leaves are written: the value less the difference and the other leaves. -/
def write (t : Tape s Row Cover) (b : Book s Row Cover) (sums : Pair → Cover → Option F) : Tape s Row Cover := fun p i c x =>
  match value t b sums p i with
  | some g => if x = s.Δ p c then g.eval (s.col c) - diff t p i c - ∑ y ∈ univ.erase x, t p i c y else t p i c x
  | none => t p i c x

/-- The simulator: uniform differences, a uniform polynomial with its sum, sums from digits and keys, and leaves at the fall. -/
def simulator : System (Leak s Row Cover) (Out s Row Cover) (Tape s Row Cover)
  | _, .nothing, _ => .nothing
  | _, .look p, t => .leaves (held t p)
  | _, .row p r, t => .sent (diff t p (.inl r))
  | _, .cover p m, t => .sent (diff t p (.inr m))
  | _, .opens p m W σ keys, t => .opened (drawn t p m σ) fun c => s.ι (s.Δ p c) * (drawn t p m σ).eval (s.col c) -
      (key t p (.inr m) c + ∑ r, (W r).eval (s.col c) * key t p (.inl r) c + keys c)
  | ls, .fall j b, t => .leaves (own (write t b (told ls)) j)

/-- The ideal system: the simulator behind the functionality. -/
def ideal : System (Act s Row Cover) (Out s Row Cover) (Tape s Row Cover) :=
  fun as a t => simulator (leaks as) (leak as a) t

/-- **Rows.** Each event has the same chance in the real system and in the ideal one, for each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (F Pair Digit Row Cover : Type) [Field F] [Fintype F] [Fintype Pair] [Fintype Digit] [Fintype Row] [Fintype Cover]
    (s : Setting N F Pair Digit) (env : Env (Act s Row Cover) (Out s Row Cover)) (n : ℕ)
    (W : List (Act s Row Cover × Out s Row Cover) → Prop), s.Fits → chance real env n W = chance ideal env n W

end Glaze.Falls.Rows

end
