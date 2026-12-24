import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.Circuit.Statement.Fidelity.ListMeaning
import Aggregate.Circuit.Statement.Fidelity.Stack
import Aggregate.Circuit.Statement.Fidelity.Whole
/-! # The inner proof's tables in a term list

A system's term list holds the outer proof's circuit at table 0 and the inner proof's six fixed tables at tables 8 to
13 (section 6 of specs/aggregate-proof-system.md and section 10 of specs/aggregate-inner-proof.md). This module lists the entries
that each of these six tables must have, computed from the slot circuit, the wirings and the link's table omega. For
each place it lists the columns of the entries, except at table 10, where a place names a column and the list names
places. It defines a test of a term list against these lists and states what the answer true of the test gives. It
also gathers the entries of all 16 tables of a list read from bytes, and states that their weighted sum at each point
is the extension Tab of the tables for a system with four table bits whose matrices and stack sizes are those of the
list. -/
open Aggregate.Circuit.Rounds Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Inner.Tables

namespace Aggregate.Iop.Fidelity.Stack

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Inner Aggregate.Iop.Fields Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each

/-- The result is the column 64 w + b, which names bit b of word w, whose value the term puts on bit `b'` of its
expression, or none. For `rot w m r`, b is (`b'` - `r`) mod 64, and the column exists when bit b of `m` is set. For
`spread w s m`, b is `s`, and the column exists when `s` < 64 and bit `b'` of `m` is set. -/
def source (b' : ℕ) : Circ.Term → Option ℕ
  | .rot w m r => let b := (b' + 64 - r % 64) % 64; if m.getLsbD b then some (64 * w + b) else none
  | .spread w s m => if s < 64 ∧ m.getLsbD b' then some (64 * w + s) else none

/-- This is the slot circuit `eachCirc` with the constant at each position in `pub` replaced by zero. Its constants give
the table Kc (table 9), which holds 0 at the 27 message positions (section 8 of specs/aggregate-inner-proof.md). -/
def kcCirc : Circ.CCirc := remap eachCirc (fun p k => if p ∈ pub then 0 else k) id

/-- For `ty` from 8 to 13, the list holds the columns that table `ty` must have at place `p` (selector p mod 4, row p / 4)
in the layout of section 10 of specs/aggregate-inner-proof.md, read in turn from `eachCirc`, `kcCirc`, the wirings
gamma, beta and alpha of `T`, and omega. At table 8 the place names an expression and a bit, and each term that
reaches this bit from a column below 2^19 gives that column, so a column can repeat. At table 10, p / 4 names a column
and the list names places, and the list is empty out of range or unless p mod 4 = 0. -/
def want (T : Tabs) (ty p : ℕ) : List ℕ :=
  let sel := p % 4
  let x := p / 4
  let ρ := x % 16 + 16 * sel + 64 * (x / 16)
  let r := x % 16 + 16 * sel + 64 * (x / 32)
  let cell := r / 16 + 2 ^ T.lc * (r % 16)
  let i := 16 * (cell % 2 ^ T.lc) + cell / 2 ^ T.lc
  let below (n : ℕ) (o : Option ℕ) := (o.filter (· < 2 ^ n)).toList
  if ty = 8 then
    ((exprAt eachCirc (ρ / 64 % 2) (ρ / 128)).terms.filterMap (source (ρ % 64))).filter (· < 2 ^ 19)
  else if ty = 9 then
    if (exprAt kcCirc (ρ / 64 % 2) (ρ / 128)).konst.getLsbD (ρ % 64) then [0] else []
  else if ty = 10 then
    let j := 32 * (T.mc + x % 2 ^ T.lmc) + x / 2 ^ T.lmc
    if sel = 0 ∧ x < 2 ^ (T.lmc + 5) then (below T.lc (T.cells (j / 32))[j % 32]?).map fun c =>
      4 * (c % 16 + 32 * (c / 64)) + c / 16 % 4 else []
  else if x.testBit 4 then []
  else if ty = 13 then (if r < 2 ^ 11 then below 9 (omegaAt r) else [])
  else if 2 ^ (T.lc + 4) ≤ r ∨ 2 ^ (T.lc + 4) ≤ cell then []
  else if ty = 11 then
    (below (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8)) (T.beta (T.cell (i / 16)) (i % 16))).map
      fun c => c / 2 ^ T.lm % 8 + 8 * (c % 2 ^ T.lm) + 2 ^ (T.lm + 3) * (c / 2 ^ (T.lm + 3))
  else below (3 + T.le + 2 + 1) (Tabs.alpha (T.cell (i / 16)) (i % 16))

/-- The list holds `want T ty` under `cache` for the inner proof's six fixed tables, `ty` = 8 to 13 in rising order. -/
def wants (T : Tabs) : List Want := [8, 9, 10, 11, 12, 13].map fun ty => cache (want T ty)

/-- The test of the term list `bytes` for the system byte `byte`, whose inner proofs are to have 2^`ln` slots. It looks up
the layout `ly` and the circuit `x` of the byte and parses the bytes into a list `L`, and it answers false if one of
the three fails. Otherwise it answers true exactly if `x.c.n` is `ln`, the sizes `x.S.mu` and `x.S.m` are `ly.MU` and
`ly.M`, and `listOk` accepts `L` against the wanted rows `W`. -/
def test (W : List Want) (ln byte : ℕ) (bytes : List UInt8) : Bool :=
  match lays.lookup byte, All.circuitOf byte, Tie.read bytes with
  | some ly, some (_, x), some L =>
    x.c.n = ln && x.S.mu = ly.MU && x.S.m = ly.M && listOk W ly ln x.cz L
  | _, _, _ => false

/-- The list holds the entries of tables 0 to 15 of the term list `L`, each with its table number, selector, row, column
and value in `E4`. `KeyStmt` claims that their weighted sum at a point is the extension Tab of the tables. It assumes
that `L` is read from bytes and that the system has the matrices and stack sizes of `L`, with four table bits. -/
noncomputable def keyOf (L : Terms) : List (ClaimFold.Entry E4) :=
  (List.range 16).flatMap fun ty => (L.entries val4 ty).map fun e => ⟨ty, e.sel, e.row, e.col, e.e⟩

/-- This statement claims that the extension Tab of a system's tables equals the sum of the entries of the term list at
every point. It assumes that `bytes` parse to the term list `L`, that the system `S` has the matrices `mats L`, that
`L` has the dimensions `(S.MU, S.M, 4)`, and that `S.lty = 4`. Under these hypotheses, `S.tab P` equals
`ClaimFold.entrySum` over `keyOf L`, the entries of all 16 tables, at the point `P`. -/
def KeyStmt : Prop :=
  ∀ (bytes : List UInt8) (L : Terms) (S : Sys K E2 E4) (P : ℕ → E4), Tie.read bytes = some L →
    S.Ms = mats L → L.stack = (S.MU, S.M, 4) → S.lty = 4 →
    S.tab P = entrySum S.MU S.M (keyOf L) fun i => P i

/-- Let `c` be a size class in `pinnedClasses`, and let `test` answer true on `byte` and `bytes` for the wanted rows and
the count of slot bits of `c`. Then the bytes parse to a term list `L`, the byte names a circuit `x` with the same
count of slot bits, and some `p` in `pins` has this byte. For every such `p`, the sizes `x.S.mu` and `x.S.m` are
`p.MU` and `p.M`, and the entries `keyOf L` meet `MessageClaim.KeyOk` at the layout of `p`. These entries hold the
inner proof's tables in the sense of `Top.Stacked`, for every `Z`, bitmap `bm` and count `s` with `Z.M = c.2.rm β bm
s`. For all `gm` and `st` and every point `P`, the extension Tab of the system `p.sys gm (mats L) st` at `P` equals
the sum `ClaimFold.entrySum` over these entries. -/
def StackStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ (byte : ℕ) (bytes : List UInt8), test (wants c.2) c.1.n byte bytes = true →
    ∃ L x each, Tie.read bytes = some L ∧ All.circuitOf byte = some (each, x) ∧ x.c.n = c.1.n ∧
      (∃ p ∈ pins, p.byte = byte) ∧ ∀ p ∈ pins, p.byte = byte →
        x.S.mu = p.MU ∧ x.S.m = p.M ∧
        (∀ (Z : Statement) bm s, Z.M = c.2.rm β bm s → Top.Stacked Z p.MU p.M x.cz (keyOf L)) ∧
        MessageClaim.KeyOk p.MU c.1.n p.ly.mu p.ly.sl p.ly.cut (keyOf L) ∧
        ∀ gm st (P : ℕ → E4),
          (p.sys gm (mats L) st).tab P = entrySum p.MU p.M (keyOf L) fun i => P i

end Aggregate.Iop.Fidelity.Stack
