import NistP.Scalar.WindowGroup

/-!
# Combs of any shape (definitions)

A comb is given by the term that says how its entries are put together: any number of tables, any teeth,
any spacing, any order and bracketing, with separate doublings or fused steps.  It is a tree that uses each
place once, with the weight `2 ^ place`; tripled digits and fractional teeth are not terms.  The bits of a number `x`
are read as signs (`+` for a set bit, `-` for a clear one) or, in an unsigned comb, as digits `1` and `0`.
The theorems are in `CombTermThm` and `CombPlain`; `CombScheduleThm`
ties the terms to points and to schedules.
-/
namespace NistP

/-- The sum over the places of the mask `M`: of `±2 ^ i` (signed) or of `2 ^ i` and `0` (unsigned). -/
def placeSum (signed : Bool) (x M : ℕ) : ℤ := if signed then sval x M else (x &&& M : ℕ)

inductive Comb where
  /-- column `j` of a table whose teeth are the ones of `T` and whose entries have `c` besides -/
  | entry (T j : ℕ) (c : ℤ := 0)
  /-- `2 A` -/
  | dbl (a : Comb)
  /-- `A + B` by the chord -/
  | add (a b : Comb)
  /-- `2 R + T` as `(R + T) + R`, or, if `opp`, by a formula that is right for `T = -R` too -/
  | dblAdd (r t : Comb) (opp : Bool)
  /-- `4 R + T` by one formula that is right unless `2 R = T` or a point is at infinity (`quad-add-7r4`) -/
  | quadAdd (r t : Comb)
  /-- `(R + A) + (R + B)` -/
  | col (r a b : Comb)
  deriving Repr, DecidableEq

namespace Comb

/-- The multiple of the base point. -/
def val (sg : Bool) (x : ℕ) : Comb → ℤ
  | entry T j c => placeSum sg (x >>> j) T + c
  | dbl a => 2 * a.val sg x
  | add a b => a.val sg x + b.val sg x
  | dblAdd r t _ => 2 * r.val sg x + t.val sg x
  | quadAdd r t => 4 * r.val sg x + t.val sg x
  | col r a b => 2 * r.val sg x + a.val sg x + b.val sg x

/-- No step is exceptional for a base point of odd order `n`, and no entry or result is at infinity. -/
def Ok (n : ℕ) (sg : Bool) (x : ℕ) : Comb → Prop
  | entry T j c => NzMod n ((entry T j c).val sg x)
  | dbl a => a.Ok n sg x
  | add a b => a.Ok n sg x ∧ b.Ok n sg x ∧ AddOkZ n (a.val sg x) (b.val sg x)
  | dblAdd r t false => r.Ok n sg x ∧ t.Ok n sg x ∧ DblAddOkZ n (r.val sg x) (t.val sg x)
  | dblAdd r t true => r.Ok n sg x ∧ t.Ok n sg x ∧ NzMod n (r.val sg x - t.val sg x) ∧
      NzMod n (2 * r.val sg x + t.val sg x)
  | quadAdd r t => r.Ok n sg x ∧ t.Ok n sg x ∧ NzMod n (2 * r.val sg x - t.val sg x) ∧
      NzMod n (4 * r.val sg x + t.val sg x)
  | col r a b => r.Ok n sg x ∧ a.Ok n sg x ∧ b.Ok n sg x ∧ AddOkZ n (r.val sg x) (a.val sg x) ∧
      AddOkZ n (r.val sg x) (b.val sg x) ∧
      AddOkZ n (r.val sg x + a.val sg x) (r.val sg x + b.val sg x)

/-- For formulas that handle operands at infinity by masks: no addition of two finite points is
exceptional (separate doublings only; `nzMod_iff` and `addOkZ_iff` carry this over to points). -/
def Masked (n : ℕ) (sg : Bool) (x : ℕ) : Comb → Prop
  | dbl a => a.Masked n sg x
  | add a b => a.Masked n sg x ∧ b.Masked n sg x ∧
      (NzMod n (a.val sg x) → NzMod n (b.val sg x) → AddOkZ n (a.val sg x) (b.val sg x))
  | c => c matches entry ..

/-- The number of doublings still to come: the value is a sum over places, divided by `2 ^ column`. -/
def column : Comb → ℕ
  | entry _ j _ => j
  | dbl a => a.column - 1
  | add a _ | dblAdd _ a _ | quadAdd _ a | col _ a _ => a.column

/-- The bit positions of the scalar that are used. -/
def places : Comb → ℕ
  | entry T j _ => T <<< j
  | dbl a => a.places
  | add a b | dblAdd a b _ | quadAdd a b => a.places + b.places
  | col r a b => r.places + a.places + b.places

/-- The offsets, with the weight that they have at the end. -/
def offset : Comb → ℤ
  | entry _ j c => 2 ^ j * c
  | dbl a => a.offset
  | add a b | dblAdd a b _ | quadAdd a b => a.offset + b.offset
  | col r a b => r.offset + a.offset + b.offset

/-- Each place is used once, and the operands of a step stand in the right columns. -/
def wf : Comb → Bool
  | entry .. => true
  | dbl a => a.wf && 1 ≤ a.column
  | add a b => a.wf && b.wf && a.places &&& b.places == 0 && a.column == b.column
  | dblAdd r t _ => r.wf && t.wf && r.places &&& t.places == 0 && r.column == t.column + 1
  | quadAdd r t => r.wf && t.wf && r.places &&& t.places == 0 && r.column == t.column + 2
  | col r a b => r.wf && a.wf && b.wf && r.places &&& a.places == 0 && r.places &&& b.places == 0 &&
      a.places &&& b.places == 0 && r.column == a.column + 1 && a.column == b.column

/-- The sum over the places `A`, plus `k` times the sum over the places `B`, plus `c`. -/
structure Rel where
  A : ℕ
  k : ℤ
  B : ℕ
  c : ℤ
  deriving Repr, DecidableEq

def Rel.val (sg : Bool) (x : ℕ) (r : Rel) : ℤ := placeSum sg x r.A + r.k * placeSum sg x r.B + r.c

/-- `a + k b`, both at the weight that they have at the end. -/
def rel (a : Comb) (k : ℤ) (b : Comb) : Rel := ⟨a.places, k, b.places, a.offset + k * b.offset⟩

/-- The numbers that must not be multiples of `n`.  The factor `±2` stands where an accumulator meets an
operand before it is doubled. -/
def rels : Comb → List Rel
  | entry T j c => [⟨T <<< j, 0, 0, 2 ^ j * c⟩]
  | dbl a => a.rels
  | add a b => a.rels ++ b.rels ++ [rel a (-1) b, rel a 1 b]
  | dblAdd r t opp => r.rels ++ t.rels ++ [rel r (-2) t, rel r 1 t] ++ if opp then [] else [rel r 2 t]
  | quadAdd r t => r.rels ++ t.rels ++ [rel r (-2) t, rel r 1 t]
  | col r a b => r.rels ++ a.rels ++ b.rels ++
      [rel r (-2) a, rel r 2 a, rel r (-2) b, rel r 2 b, rel a (-1) b, rel (add r a) 1 b]

/-- Only entries without offsets, doublings and additions. -/
def plain : Comb → Bool
  | entry _ _ c => c == 0
  | dbl a => a.plain
  | add a b => a.plain && b.plain
  | _ => false

/-- The bit positions of the entries. -/
def entries : Comb → List ℕ
  | entry T j _ => [T <<< j]
  | dbl a => a.entries
  | add a b | dblAdd a b _ | quadAdd a b => a.entries ++ b.entries
  | col r a b => r.entries ++ a.entries ++ b.entries

/-- The places of the two operands, for each addition of a plain comb. -/
def adds : Comb → List (ℕ × ℕ)
  | dbl a => a.adds
  | add a b => a.adds ++ b.adds ++ [(a.places, b.places)]
  | _ => []

/-! ## The classical multi-comb -/

/-- `t` teeth, `c` bit positions apart, from bit position `b` on. -/
def teeth (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => teeth b c t + 2 ^ (b + c * t)

/-- Tables with `t` teeth and `c` columns each, from place `b` up: teeth and columns. -/
def stack : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | b, (t, c) :: l => (teeth b c t, c) :: stack (b + c * t) l

/-- The entries of column `j` are added one by one, in the order of the list. -/
def addColumn (j : ℕ) : List (ℕ × ℕ) → Option Comb → Option Comb
  | [], r => r
  | (T, c) :: l, r =>
    addColumn j l (if j < c then some (r.elim (entry T j) (add · (entry T j))) else r)

/-- The columns from `C - 1` down to `C - i`, with a doubling between them. -/
def chain (tabs : List (ℕ × ℕ)) (C : ℕ) : ℕ → Option Comb
  | 0 => none
  | i + 1 => addColumn (C - (i + 1)) tabs ((chain tabs C i).map dbl)

end Comb
end NistP
