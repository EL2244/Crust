import NistP.Scalar.Recode

/-!
# Scalars split into parts, and schedules on sets of bit positions (definitions)

A scalar of `m L` digits `±1` is cut into `m` parts of `L` bit positions; part `j` belongs to the point
`2 ^ (L j) P`, and the parts are handled side by side in the lanes of a vector.  A column is the sum of
one digit of each part.  Compare the comb of Lim and Lee (CRYPTO 1994) and interleaved windows (Möller,
SAC 2001); here the points `2 ^ (L j) P` come from one run of doublings, as in Pippenger's algorithm (1976).

Such a schedule is a straight-line program whose values are sums of digits `±1` over sets of bit positions.
Where its rules apply, `splitCheck` finds from the sets alone for which scalars an addition is exceptional;
otherwise it returns `none`.  The language has doublings, sums and `2 R + T` by way of `R + T`.
This file needs no library beyond Lean's core.
-/
namespace NistP

/-- The lowest `w` bit positions of each of `m` parts of `L` bit positions. -/
def partsMask (L w : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => partsMask L w m + 2 ^ (L * m) * (2 ^ w - 1)

/-- The sum over `j < m` of `2 ^ (L j)` times the digit of width `w` of `X` at bit `p + L j`. -/
def partsVal (X L p w : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => partsVal X L p w m + 2 ^ (L * m) * oddDigit X (p + L * m) w

/-- Horner's rule over the columns `c - 1, .., 0` of width `w`. -/
def columnOps (X L w m : Nat) : Nat → List (Op Int)
  | 0 => []
  | c + 1 => List.replicate w .dbl ++ .add (partsVal X L (w * c) w m) :: columnOps X L w m c

/-- The same with the last doubling before each column and its addition fused. -/
def columnOpsFused (X L w m : Nat) : Nat → List (Op Int)
  | 0 => []
  | c + 1 =>
    List.replicate (w - 1) .dbl ++ .dblAdd (partsVal X L (w * c) w m) :: columnOpsFused X L w m c

/-- The one odd scalar for which the last column is added to itself. -/
def splitBad (n L w m : Nat) : Nat := n ^^^ 2 * partsMask L w m

/-! ## Schedules -/

/-- A line defines the next register: a point taken from a table (the sum over the bit positions `M`, counted
from bit position `s`), a double, a sum, or `2 R + T` by one formula. -/
inductive SplitLine where
  | leaf (s M : Nat)
  | dbl (i : Nat)
  | add (i j : Nat)
  | dblAdd (i j : Nat)
  deriving Repr, DecidableEq

/-- The multiple of `P` that a line computes, for the signs `H`. -/
def SplitLine.val (H : Nat) (regs : List Int) : SplitLine → Int
  | .leaf s M => sval (H >>> s) M
  | .dbl i => 2 * regs.getD i 0
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .dblAdd i j => 2 * regs.getD i 0 + regs.getD j 0

/-- All registers after the lines have run. -/
def splitRun (H : Nat) : List Int → List SplitLine → List Int
  | regs, [] => regs
  | regs, l :: ls => splitRun H (regs ++ [l.val H regs]) ls

/-- The number of trailing zero bits. -/
def trailingZeros (M : Nat) : Nat := if M = 0 ∨ M % 2 = 1 then 0 else trailingZeros (M / 2) + 1
decreasing_by omega

/-- The lowest bit position of `A` is below all bit positions of `B`. -/
def lowerPlace (A B : Nat) : Bool :=
  let j := trailingZeros A
  A % 2 ^ (j + 1) == 2 ^ j && B % 2 ^ (j + 1) == 0

/-- The set of bit positions (shift, mask) of the new register and the scalars for which the line is
exceptional; `none` if the rules do not decide. -/
def SplitLine.check (n t : Nat) (look : Nat → Option (Nat × Nat)) :
    SplitLine → Option ((Nat × Nat) × List Nat)
  | .leaf s M => if M ≠ 0 ∧ M < n then some ((s, M), []) else none
  | .dbl i =>
    match look i with
    | some (s + 1, M) => some ((s, 2 * M), [])
    | _ => none
  | .add i j =>
    match look i, look j with
    | some (s, A), some (s', B) =>
      if s = s' ∧ A &&& B = 0 then
        if A + B < n then some ((s, A + B), [])
        else if s = 0 ∧ A + B = 2 ^ t - 1 then
          if 2 * B < 2 ^ t then some ((s, A + B), [n, n ^^^ 2 * B])
          else if 2 * A < 2 ^ t then some ((s, A + B), [n, n ^^^ 2 * A])
          else none
        else none
      else none
    | _, _ => none
  | .dblAdd i j =>
    match look i, look j with
    | some (s', A), some (s, B) =>
      if s' = s + 1 ∧ (2 * A) &&& B = 0 ∧ A + B < n ∧ (lowerPlace A B || lowerPlace B A) then
        if 2 * A + B < n then some ((s, 2 * A + B), [])
        else if s = 0 ∧ 2 * A + B = 2 ^ t - 1 then some ((s, 2 * A + B), [n])
        else none
      else none
    | _, _ => none

/-- Register `i` of the `len` registers, which are listed from the last one back. -/
def lookBack (len : Nat) (rev : List (Nat × Nat)) (i : Nat) : Option (Nat × Nat) :=
  if i < len then rev[len - 1 - i]? else none

/-- The sets of bit positions of all registers (from the last one back), and all exceptional scalars. -/
def splitSyms (n t : Nat) :
    Nat → List (Nat × Nat) → List SplitLine → Option (List (Nat × Nat) × List Nat)
  | _, rev, [] => some (rev, [])
  | len, rev, l :: ls =>
    match l.check n t (lookBack len rev) with
    | none => none
    | some (r, e) =>
      match splitSyms n t (len + 1) (r :: rev) ls with
      | none => none
      | some (rs, es) => some (rs, e ++ es)

/-- The checker: the list of the exceptional odd scalars below `2 ^ t` of a schedule whose last register
is the whole scalar. -/
def splitCheck (n t : Nat) (prog : List SplitLine) : Option (List Nat) :=
  match splitSyms n t 0 [] prog with
  | some (rs, es) => if 2 ^ t ≤ 3 * n ∧ rs.head? = some (0, 2 ^ t - 1) then some es else none
  | none => none

/-- The lines are not exceptional for any odd scalar below `2 ^ t` (for a schedule without its last line). -/
def splitClean (n t : Nat) (ls : List SplitLine) : Bool :=
  match splitSyms n t 0 [] ls with
  | some (_, []) => 2 ^ t ≤ 3 * n
  | _ => false

/-! ## Generators of schedules -/

/-- One level of a tree: neighbours are added; `next` is the number of the next register. -/
def pairLines (next : Nat) : List Nat → List SplitLine × List Nat
  | a :: b :: rest => (.add a b :: (pairLines (next + 1) rest).1, next :: (pairLines (next + 1) rest).2)
  | l => ([], l)

theorem pairLines_length (next : Nat) (l : List Nat) : (pairLines next l).2.length = (l.length + 1) / 2 := by
  fun_induction pairLines next l with
  | case1 next a b rest ih => simp only [List.length_cons, ih]; omega
  | case2 next l h =>
    match l, h with
    | [], _ | [_], _ => simp
    | a :: b :: r, h => exact (h a b r rfl).elim

/-- A balanced tree of sums over the registers `rs`: its lines and the register of the total. -/
def sumTree (next : Nat) : List Nat → List SplitLine × Nat
  | [] => ([], 0)
  | [r] => ([], r)
  | a :: b :: rs =>
    let lv := pairLines next (a :: b :: rs)
    let up := sumTree (next + lv.1.length) lv.2
    (lv.1 ++ up.1, up.2)
termination_by l => l.length
decreasing_by simp only [pairLines_length, List.length_cons]; omega

/-- A column: table entries with the masks `Ms` at shift `s`, summed by a tree. -/
def columnLines (next s : Nat) (Ms : List Nat) : List SplitLine × Nat :=
  let tr := sumTree (next + Ms.length) ((List.range Ms.length).map (next + ·))
  (Ms.map (.leaf s) ++ tr.1, tr.2)

/-- `k` doublings of register `r`. -/
def dblLines (next r : Nat) : Nat → List SplitLine × Nat
  | 0 => ([], r)
  | k + 1 => (.dbl r :: (dblLines (next + 1) next k).1, (dblLines (next + 1) next k).2)

/-- Horner's rule: the accumulator is in register `acc`, at shift `s`; each further column is given by
its shift and its entries' masks. -/
def hornerLines (fused : Bool) (next acc s : Nat) : List (Nat × List Nat) → List SplitLine
  | [] => []
  | (s', Ms) :: cols =>
    let col := columnLines next s' Ms
    let d := dblLines (next + col.1.length) acc (if fused then s - s' - 1 else s - s')
    let r := next + col.1.length + d.1.length
    col.1 ++ d.1 ++ (if fused then .dblAdd d.2 col.2 else .add d.2 col.2) ::
      hornerLines fused (r + 1) r s' cols

/-- The schedule of columns, the highest first. -/
def columnProg (fused : Bool) : List (Nat × List Nat) → List SplitLine
  | [] => []
  | (s, Ms) :: cols =>
    let col := columnLines 0 s Ms
    col.1 ++ hornerLines fused col.1.length col.2 s cols

/-- The columns of width `w` of `e g` parts of `L` bit positions, where a table entry covers `g` neighbouring
parts. -/
def splitColumns (L w g e : Nat) : List (Nat × List Nat) :=
  (List.range (L / w)).reverse.map fun c =>
    (w * c, (List.range e).map fun j => 2 ^ (L * g * j) * partsMask L w g)

end NistP
