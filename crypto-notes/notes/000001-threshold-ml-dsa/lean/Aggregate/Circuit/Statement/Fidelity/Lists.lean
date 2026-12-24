import Aggregate.Circuit.Statement.Fidelity.Limbs
/-! # Term lists of a system and the test that a recorded circuit stands in them

This module reads the plain file form of a term list (section 6 of specs/aggregate-proof-system.md) and lists the
matrix entries that its terms stand for. It then defines a test that each row of a recorded circuit, under a given
placement of its variables, equals the row of table 0 at its place. The test puts no condition on rows of table 0
outside the placed rows and the 16 rows of each placed group. It also checks that the circuit's calls of the
permutation and its ANDs lie in the right banks. The layout numbers that the test takes are held in one structure. -/

namespace Aggregate.Iop.Fidelity.Tie

/-- The four limbs of a value in the term list, lowest first. -/
abbrev Limbs := Nat × Nat × Nat × Nat

/-- One term of a list. `ty` is the table, `tpl` the template, `r0` and `sr` the first row block and its step, and `c0`
and `sc` the first column block and its step. `len` is the length of the run, and `coef` is the index of the
coefficient's value. -/
structure Term where (ty tpl r0 sr c0 sc len coef : Nat)
deriving DecidableEq

/-- A decoded term list. `stack` holds MU, MR and the count of table bits, and `dims` holds each table's column bits, row
bits and `rb`. `vals` holds the values with value 0 equal to the element 1, `tpls` holds each template's `rb` and its
entries (position, value index), and `terms` holds the terms. -/
structure Terms where
  stack : Nat × Nat × Nat
  dims : Array (Nat × Nat × Nat)
  vals : Array Limbs
  tpls : Array (Nat × List (Nat × Nat))
  terms : List Term
deriving DecidableEq

/-- Decodes a byte string as unsigned LEB128 integers, seven bits a byte, lowest group first. A byte below 128 closes the
open number. It returns none if the last number is left open, and it does not test that encodings are minimal. -/
def varints (b : List UInt8) : Option (List Nat) :=
  let r := b.foldl (init := (0, 0, #[])) fun (s : Nat × Nat × Array Nat) x =>
    if x.toNat < 128 then (0, 0, s.2.2.push (s.1 + x.toNat * 2 ^ s.2.1))
    else (s.1 + (x.toNat - 128) * 2 ^ s.2.1, s.2.1 + 7, s.2.2)
  if r.2.1 = 0 then some r.2.2.toList else none

/-- A reader takes one item from the front of a list of numbers and returns the item with the rest, or none. -/
abbrev Rd (α : Type) := List Nat → Option (α × List Nat)

/-- Reads `n` items with the reader `f` and appends them to the array `a`. It fails if any read fails. -/
def many {α : Type} (f : Rd α) : Nat → Array α → Rd (Array α)
  | 0, a, l => some (a, l)
  | n + 1, a, l => match f l with
    | none => none
    | some (x, l) => many f n (a.push x) l

/-- Reads a count, then that many items, appended to the array `a`. It fails on an empty list. -/
def counted {α : Type} (f : Rd α) (a : Array α) : Rd (Array α)
  | [] => none
  | n :: l => many f n a l

/-- Reads two numbers as a pair. -/
def rdPair : Rd (Nat × Nat)
  | a :: b :: l => some ((a, b), l)
  | _ => none

/-- Reads three numbers as a triple. -/
def rdTriple : Rd (Nat × Nat × Nat)
  | a :: b :: c :: l => some ((a, b, c), l)
  | _ => none

/-- Reads four numbers as the limbs of a value, lowest first. -/
def rdLimbs : Rd Limbs
  | a :: b :: c :: d :: l => some ((a, b, c, d), l)
  | _ => none

/-- Reads a template: its `rb`, then a count and that many entries, each a position and a value index. -/
def rdTemplate : Rd (Nat × List (Nat × Nat))
  | [] => none
  | rb :: l => (counted rdPair #[] l).map fun r => ((rb, r.1.toList), r.2)

/-- Reads the eight numbers of a term in the order of its fields. -/
def rdTerm : Rd Term
  | a :: b :: c :: d :: e :: f :: g :: h :: l => some (⟨a, b, c, d, e, f, g, h⟩, l)
  | _ => none

/-- Tests that every limb is below 2^64, and that each table has from 6 to MU column bits, at most MR row bits and an rb
of at most its row bits. Each template entry needs a position below 2^14, a row below 2^rb and an existing value
index. Each term needs an existing table, an existing template with that table's rb, an existing value index for its
coefficient, r0 + sr (len - 1) below 2^(row bits - rb), and c0 + sc (len - 1) below 2^(column bits - 6). -/
def Terms.formed (L : Terms) : Bool :=
  L.vals.all (fun v => v.1 < 2 ^ 64 && v.2.1 < 2 ^ 64 && v.2.2.1 < 2 ^ 64 && v.2.2.2 < 2 ^ 64) &&
  L.dims.all (fun d => 6 ≤ d.1 && d.1 ≤ L.stack.1 && d.2.2 ≤ d.2.1 && d.2.1 ≤ L.stack.2.1) &&
  L.tpls.all (fun p => p.2.all fun e => e.1 < 2 ^ 14 && e.1 / 64 % 64 < 2 ^ p.1 && e.2 < L.vals.size) &&
  L.terms.all fun t => match L.dims[t.ty]?, L.tpls[t.tpl]? with
    | some d, some p => p.1 = d.2.2 && t.coef < L.vals.size &&
        t.r0 + t.sr * (t.len - 1) < 2 ^ (d.2.1 - d.2.2) && t.c0 + t.sc * (t.len - 1) < 2 ^ (d.1 - 6)
    | _, _ => false

/-- Parses the plain file form: the bytes `TRW1`, then MU, MR and the count of table bits (at most 16), the layout of each
table, the counted values, templates and terms. It puts the element 1 before the listed values. It returns the list
only if no number is left over and `Terms.formed` holds. -/
def read : List UInt8 → Option Terms
  | 84 :: 82 :: 87 :: 49 :: b => do
    let (st, l) ← rdTriple (← varints b)
    if 16 < st.2.2 then none else
    let (dims, l) ← many rdTriple (2 ^ st.2.2) #[] l
    let (vals, l) ← counted rdLimbs #[(1, 0, 0, 0)] l
    let (tpls, l) ← counted rdTemplate #[] l
    let (terms, l) ← counted rdTerm #[] l
    let L : Terms := ⟨st, dims, vals, tpls, terms.toList⟩
    if l.isEmpty && L.formed then some L else none
  | _ => none

/-- An entry `e` of matrix `sel` at row `row` and column `col`. -/
structure Entry (C : Type) where
  (sel row col : Nat)
  e : C

variable {C : Type} [Add C] [Mul C] (val : Limbs → C) (L : Terms)

/-- The value with index `i`, mapped by `val`, or the image of zero limbs if the index is out of range. -/
def Terms.value (i : Nat) : C := val (L.vals.getD i (0, 0, 0, 0))

/-- The template that term `t` names, or an empty template with `rb` 0 if it does not exist. -/
def Terms.template (t : Term) : Nat × List (Nat × Nat) := L.tpls.getD t.tpl (0, [])

/-- The entries of term `t`'s template, each multiplied by the term's coefficient. A position p gives matrix p / 4096, row
p / 64 mod 64 and column p mod 64. -/
def Terms.block (t : Term) : List (Entry C) :=
  (L.template t).2.map fun x =>
    ⟨x.1 / 4096, x.1 / 64 % 64, x.1 % 64, L.value val t.coef * L.value val x.2⟩

/-- Moves a template entry to pair `i` of term `t`'s run. The row becomes 2^rb (r0 + sr i) + r and the column becomes 64
(c0 + sc i) + c. -/
def Terms.moved (t : Term) (i : Nat) (e : Entry C) : Entry C :=
  ⟨e.sel, 2 ^ (L.template t).1 * (t.r0 + t.sr * i) + e.row, 64 * (t.c0 + t.sc * i) + e.col, e.e⟩

/-- All entries that the terms of table `ty` stand for, for each pair of each run and each entry of its template. -/
def Terms.entries (ty : Nat) : List (Entry C) :=
  (L.terms.filter fun t => t.ty = ty).flatMap fun t =>
    (List.range t.len).flatMap fun i => (L.block val t).map (L.moved t i)

/-- Holds the layout numbers of one system: the witness has 2^`mu` words, a bank has 2^`lu` instances, calls lie in the
banks from `nn` to `nb` - 1, and the next `na` banks hold ANDs. Table 0 has 2^(`mi` + 5) rows, the statement takes
2^`sl` addresses, and the last `cut` words of the witness are not committed. The fields `MU`, `M` and `lty` are the
stack's column bits, row bits and table bits. -/
structure Lay where (mu lu nn nb na mi sl cut MU M lty : Nat)
deriving DecidableEq

/-- A placement of a recorded circuit, as tables indexed by the recording's numbers. `wire` gives the address of a plain
variable, `unit` the instance of each call of the permutation, and `and` the place of each AND slot. `row` and `lin`
give the matrix row of each product row and each linear row, and `group` gives the index n of each group of 16 summed
rows. -/
structure Cert where (wire unit and row group lin : Array Nat)

/-- Gives the logical address of variable `v`, with kind v / 2^60 and index x = v mod 2^60, where a missing entry of the
placement reads as 0. Kind 0 is entry x of `wire`, kind 1 is column x mod 64 of the instance that `unit` gives to call
x / 64, and kind 2 is column (a mod 8) + 8 (x mod 4) of instance a / 8, where a is entry x / 4 of `and`. Kind 3 is
word x of the statement, at 2^mu - cut - 2^sl + x, and any other kind is the address x itself. -/
def addrOf (ly : Lay) (P : Cert) (v : Nat) : Nat :=
  let k := v / 2 ^ 60
  let x := v % 2 ^ 60
  if k = 0 then P.wire.getD x 0
  else if k = 1 then 64 * P.unit.getD (x / 64) 0 + x % 64
  else if k = 2 then 64 * (P.and.getD (x / 4) 0 / 8) + P.and.getD (x / 4) 0 % 8 + 8 * (x % 4)
  else if k = 3 then 2 ^ ly.mu - ly.cut - 2 ^ ly.sl + x
  else x

/-- Entries sorted by row: place 4 x + j holds the columns and values of row x of matrix j. -/
abbrev Table (C : Type) := Array (List (Nat × C))

/-- Adds an entry to its row of the table. It ignores entries with a matrix index of 4 or more and rows outside the table. -/
def put (T : Table C) (e : Entry C) : Table C :=
  if e.sel < 4 then T.modify (4 * e.row + e.sel) ((e.col, e.e) :: ·) else T

/-- The entries of table 0 sorted by row, for 2^m rows of each of the four matrices. It computes each term's scaled
template once. -/
def table (m : Nat) : Table C :=
  (L.terms.filter fun t => t.ty = 0).foldl (init := Array.replicate (4 * 2 ^ m) []) fun T t =>
    let es := L.block val t
    (List.range t.len).foldl (init := T) fun T i => es.foldl (init := T) fun T e => put T (L.moved t i e)

/-- Returns `z` plus the sum of the values that list `l` places at column `y`. -/
def sumAt (z : C) (l : List (Nat × C)) (y : Nat) : C :=
  l.foldl (init := z) fun s t => if t.1 = y then s + t.2 else s

variable [DecidableEq C]

/-- Tests that two rows have the same sum at every column that either of them names, with `z` as the zero. -/
def same (z : C) (a b : List (Nat × C)) : Bool :=
  (a ++ b).all fun t => sumAt z a t.1 = sumAt z b t.1

/-- Tests that the linear form `l`, with its variables mapped to addresses by `addrOf`, uses only addresses below 2^mu. It
also tests that the form equals row `x` of matrix `j` of the table. -/
def stands (ly : Lay) (P : Cert) (T : Table C) (j x : Nat) (l : Lc C) : Bool :=
  let b := List.map (fun t => (addrOf ly P t.1, t.2)) l
  b.all (fun t => t.1 < 2 ^ ly.mu) && same (val (0, 0, 0, 0)) (T.getD (4 * x + j) []) b

/-- Tests a recorded product row. Its placed row x must be below 2^(mi + 5) and have bit 4 clear, so that it lies among
the rows of item 1 of the constraint system. Its three forms must be row x of matrices 0, 1 and 2. -/
def plainOk (ly : Lay) (P : Cert) (T : Table C) (r : Nat × Lc C × Lc C × Lc C) : Bool :=
  let x := P.row.getD r.1 0
  x < 2 ^ (ly.mi + 5) && !x.testBit 4 && stands val ly P T 0 x r.2.1 &&
    stands val ly P T 1 x r.2.2.1 && stands val ly P T 2 x r.2.2.2

/-- Tests that a recorded group has at most 16 product pairs and that its placed index n is below 2^mi. For each r below
16, row r + 16 + 32 n must equal the two forms of pair r in matrices 0 and 1 (zero if the pair is missing), and in
matrix 2 the group's last form at r = 0 and zero otherwise. Each comparison uses `stands`, which maps variables to
addresses by `addrOf` and requires every address to be below 2^mu. -/
def groupOk (ly : Lay) (P : Cert) (T : Table C) (g : Nat × List (Lc C × Lc C) × Lc C) : Bool :=
  let n := P.group.getD g.1 0
  g.2.1.length ≤ 16 && n < 2 ^ ly.mi && (List.range 16).all fun r =>
    stands val ly P T 0 (r + 16 + 32 * n) (g.2.1.getD r ([], [])).1 &&
    stands val ly P T 1 (r + 16 + 32 * n) (g.2.1.getD r ([], [])).2 &&
    stands val ly P T 2 (r + 16 + 32 * n) (if r = 0 then g.2.2 else [])

/-- Tests a recorded linear row: its placed row lies below 2^(mi + 5), and row x of matrix 3 equals its form. -/
def linOk (ly : Lay) (P : Cert) (T : Table C) (r : Nat × Lc C) : Bool :=
  let x := P.lin.getD r.1 0
  x < 2 ^ (ly.mi + 5) && stands val ly P T 3 x r.2

/-- Tests that call `u` of the permutation has an index below 2^54. It also tests that the bank of its instance is at
least `nn` and below `nb`, so that it is a call bank. -/
def unitOk (ly : Lay) (P : Cert) (u : Nat) : Bool :=
  let bank := P.unit.getD u 0 / 2 ^ ly.lu
  u < 2 ^ 54 && ly.nn ≤ bank && bank < ly.nb

/-- Tests that the instance that holds AND slot `n` lies in a bank that is at least `nb` and below `nb` + `na`, so that it
is an AND bank. -/
def andOk (ly : Lay) (P : Cert) (n : Nat) : Bool :=
  let bank := P.and.getD n 0 / 8 / 2 ^ ly.lu
  ly.nb ≤ bank && bank < ly.nb + ly.na

/-- Tests that the list has the layout's `MU`, `M` and `lty`, that table 0 has `mu` column bits, mi + 5 row bits and rb 5,
and that `sl` is at most 60. The recording must have no failure and no open form, and every product row, group and
linear row must stand in table 0 at its place. Every recorded call must pass `unitOk`, the AND slots must number at
most 2^58 and each pass `andOk`, and every recorded AND must name an existing slot. -/
def check (ly : Lay) (P : Cert) (s : Sh C) : Bool :=
  let T := table val L (ly.mi + 5)
  L.stack = (ly.MU, ly.M, ly.lty) && L.dims[0]? = some (ly.mu, ly.mi + 5, 5) &&
    !s.bad && s.pend.isEmpty &&
    s.plain.all (plainOk val ly P T) && s.grp.all (groupOk val ly P T) && s.lin.all (linOk val ly P T) &&
    s.ran.all (unitOk ly P) && s.nand ≤ 2 ^ 58 && ly.sl ≤ 60 && s.ands.all (· < s.nand) &&
    (List.range s.nand).all (andOk ly P)

/-- The layouts of 24 systems, each under its system byte. An entry gives `mu`, `lu` = 6, `nn` = 0, `nb`, `na`, `mi` = m -
5, `sl` and `cut`, then the stack's column bits `MU`, row bits `M` (MR in the specification) and table bits `lty` = 4.
The last twelve entries are the systems of the ring digest, with the numbers of section 1 of specs/two-layer-variants.md. -/
def lays : List (Nat × Lay) := [
  (185, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (187, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (189, ⟨22, 6, 0, 509, 3, 16, 9, 1572864, 22, 21, 4⟩),
  (191, ⟨22, 6, 0, 509, 3, 16, 9, 1572864, 22, 21, 4⟩),
  (231, ⟨20, 6, 0, 149, 1, 14, 9, 294912, 20, 19, 4⟩),
  (233, ⟨20, 6, 0, 149, 1, 14, 9, 294912, 20, 19, 4⟩),
  (235, ⟨22, 6, 0, 592, 3, 16, 9, 1179648, 22, 21, 4⟩),
  (237, ⟨22, 6, 0, 592, 3, 16, 9, 1179648, 22, 21, 4⟩),
  (247, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (249, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (251, ⟨22, 6, 0, 712, 4, 16, 10, 524288, 22, 21, 4⟩),
  (253, ⟨22, 6, 0, 712, 4, 16, 10, 524288, 22, 21, 4⟩),
  (17, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (19, ⟨20, 6, 0, 128, 1, 13, 8, 393216, 20, 18, 4⟩),
  (21, ⟨22, 6, 0, 510, 2, 16, 9, 1572864, 22, 21, 4⟩),
  (23, ⟨22, 6, 0, 510, 2, 16, 9, 1572864, 22, 21, 4⟩),
  (113, ⟨20, 6, 0, 149, 1, 14, 8, 294912, 20, 19, 4⟩),
  (115, ⟨20, 6, 0, 149, 1, 14, 8, 294912, 20, 19, 4⟩),
  (117, ⟨22, 6, 0, 593, 2, 16, 9, 1179648, 22, 21, 4⟩),
  (119, ⟨22, 6, 0, 593, 2, 16, 9, 1179648, 22, 21, 4⟩),
  (25, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (27, ⟨20, 6, 0, 179, 1, 14, 9, 131072, 21, 19, 4⟩),
  (121, ⟨22, 6, 0, 713, 2, 16, 10, 589824, 22, 21, 4⟩),
  (123, ⟨22, 6, 0, 713, 2, 16, 10, 589824, 22, 21, 4⟩)]

/-- Reads four limbs as an element of E_4 on machine words. -/
def valQ (v : Limbs) : Q := Q.of4 v.1 v.2.1 v.2.2.1 v.2.2.2

/-- The test for the system byte `byte` on the bytes of a term list, a placement `P` and a recorded circuit `s`, with
values on machine words. It returns false unless `lays` has a layout for `byte` and `read` accepts `bytes`, and
otherwise it returns the result of `check`. That check requires the layout's stack and dimensions of table 0, a
recording with no failure and nothing pending, each recorded row equal to the row of table 0 at an in-range place of
its kind with all columns below 2^mu, each call of the permutation and each AND in a bank of its kind, and the size
bounds on groups, call numbers, AND numbers and `sl`. -/
def tie (byte : Nat) (bytes : List UInt8) (P : Cert) (s : Sh Q) : Bool :=
  match lays.lookup byte, read bytes with
  | some ly, some L => check valQ L ly P s
  | _, _ => false

end Aggregate.Iop.Fidelity.Tie
