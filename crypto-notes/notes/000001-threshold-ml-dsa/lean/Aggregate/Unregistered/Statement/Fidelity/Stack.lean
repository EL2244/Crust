import Aggregate.Circuit.Statement.Fidelity.StackMeaning
import Aggregate.Unregistered.Statement.Fidelity.AllDefs
import Aggregate.Unregistered.Statement.Fidelity.Inner
import Aggregate.Unregistered.Statement.Fidelity.TieDefs
import Aggregate.Unregistered.Statement.KeyTable.Pins
/-! # The inner proof's tables in a term list, for unregistered keys

This module lists the ones of tables 8 to 13 place by place, for the form with unregistered keys. These are the six
fixed tables on which claims leave the inner verifier (section 10 of specs/aggregate-inner-proof.md, with the changes
in section 5 of specs/unregistered-keys.md). It defines a Boolean test that compares the plain file form
of a term list (section 6 of specs/aggregate-proof-system.md) with these tables. It then states what the answer true
gives. A run of the test on a file is an evaluation and not a proof. -/
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fidelity.Tie

namespace Aggregate.Iop.Fidelity.Stack.Any

open Aggregate.Iop.Fields
open Aggregate.Iop.Fidelity.Tie (read mats)
open Aggregate.Iop.Inner (exprAt)
open Aggregate.Iop.Inner.Any (pinnedClasses omegaAt)
open Aggregate.Iop.Inner.Any.Pin (Tabs)
open Aggregate.Circuit.Unregistered (sigCirc blockCirc)
open Aggregate.Circuit.Rounds.Circ (CCirc)

/-- The columns below 2^19 that row `ρ` of the table T of circuit `c` reads. The row names bit `ρ % 64` of the expression
with kind bit `ρ / 64 % 2` and index `ρ / 128`. Each term of that expression gives the column that `source` returns
for this bit, if it returns one. -/
def onesOf (c : CCirc) (ρ : ℕ) : List ℕ :=
  ((exprAt c (ρ / 64 % 2) (ρ / 128)).terms.filterMap (source (ρ % 64))).filter (· < 2 ^ 19)

/-- The list with the one column `y` if row `ρ` of the table Kc of circuit `c` holds a one, and the empty list otherwise.
The entry is bit `ρ % 64` of the constant of the expression with kind bit `ρ / 64 % 2` and index `ρ / 128`. -/
def constOf (c : CCirc) (ρ y : ℕ) : List ℕ :=
  if (exprAt c (ρ / 64 % 2) (ρ / 128)).konst.getLsbD (ρ % 64) then [y] else []

/-- The columns of the ones of table `ty` at place `p`, which names selector `p % 4` and row `p / 4`. Table 8 holds T of
the signature circuit below column 2^19 and T of the block circuit from 2^19 on, table 9 holds their Kc in columns 0
and 2^19, tables 11 and 13 hold beta and omega, and any `ty` other than 8, 9, 10, 11 and 13 gives alpha, which is
table 12. Table 10 (gamma) is listed transposed: `p % 4` must be 0, `p / 4` names a column, and the list gives the
places of the ones in that column. -/
def want (T : Tabs) (ty p : ℕ) : List ℕ :=
  let sel := p % 4
  let x := p / 4
  let ρ := x % 16 + 16 * sel + 64 * (x / 16)
  let r := x % 16 + 16 * sel + 64 * (x / 32)
  let cell := r / 16 + 2 ^ T.lc * (r % 16)
  let i := 16 * (cell % 2 ^ T.lc) + cell / 2 ^ T.lc
  let below (n : ℕ) (o : Option ℕ) := (o.filter (· < 2 ^ n)).toList
  if ty = 8 then onesOf sigCirc ρ ++ (onesOf blockCirc ρ).map (· + 2 ^ 19)
  else if ty = 9 then constOf sigCirc ρ 0 ++ constOf blockCirc ρ (2 ^ 19)
  else if ty = 10 then
    let j := 32 * (T.mc + x % 2 ^ T.lmc) + x / 2 ^ T.lmc
    if sel = 0 ∧ x < 2 ^ (T.lmc + 5) then (below T.lc (T.cells (j / 32))[j % 32]?).map fun c =>
      4 * (c % 16 + 32 * (c / 64)) + c / 16 % 4 else []
  else if x.testBit 4 then []
  else if ty = 13 then (if r < 2 ^ 12 then below 10 (omegaAt r) else [])
  else if 2 ^ (T.lc + 4) ≤ r ∨ 2 ^ (T.lc + 4) ≤ cell then []
  else if ty = 11 then
    (below (T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8)) (T.beta (T.cell (i / 16)) (i % 16))).map
      fun c => c / 2 ^ T.lm % 8 + 8 * (c % 2 ^ T.lm) + 2 ^ (T.lm + 3) * (c / 2 ^ (T.lm + 3))
  else below (3 + T.le + 2 + 1) (Tabs.alpha (T.cell (i / 16)) (i % 16))

/-- The expected ones of tables 8 to 13, in this order. Each item is `want T ty` passed through `cache`. -/
def wants (T : Tabs) : List Want := [8, 9, 10, 11, 12, 13].map fun ty => cache (want T ty)

/-- The test of the file `bytes` for the system byte `byte`, with inner proofs of 2^`ln` slots and expected tables `W`. It
answers false unless `byte` has a layout `ly` and a circuit `x`, and `bytes` parse to a term list `L`. It then
requires `x.c.n = ln`, `x.S.mu = ly.MU`, `x.S.m = ly.M` and `listOk W ly ln x.cz L`. -/
def test (W : List Want) (ln byte : ℕ) (bytes : List UInt8) : Bool :=
  match Tie.Any.lays.lookup byte, All.Any.circuitOf byte, Tie.read bytes with
  | some ly, some x, some L => x.c.n = ln && x.S.mu = ly.MU && x.S.m = ly.M && listOk W ly ln x.cz L
  | _, _, _ => false

/-- Let `c` be a pinned size class, and let `test` answer true on the tables of `c`, a system byte and a file. Then the
file parses to a term list `L`, the byte names a circuit `x` with `x.c.n = c.1.n`, and some pinned system has this
byte. For each pinned system `p` with this byte, `x.S.mu = p.MU` and `x.S.m = p.M`, and `keyOf L` meets
`MessageClaim.KeyOk` at the layout of `p`. Also `keyOf L` holds the inner proof's tables in the sense of
`Top.Any.Stacked`, for each `Z` with `Z.M = c.2.rm β s` for some count `s`. For all `gm`, `st` and points `P`, the
extension Tab of the tables of `p.sys gm (mats L) st` at `P` equals the sum `ClaimFold.entrySum` over the entries of
`keyOf L`. -/
def StackStmt : Prop :=
  ∀ c ∈ pinnedClasses, ∀ (byte : ℕ) (bytes : List UInt8), test (wants c.2) c.1.n byte bytes = true →
    ∃ L x, Tie.read bytes = some L ∧ All.Any.circuitOf byte = some x ∧ x.c.n = c.1.n ∧
      (∃ p ∈ KPin.pins, p.byte = byte) ∧ ∀ p ∈ KPin.pins, p.byte = byte →
        x.S.mu = p.MU ∧ x.S.m = p.M ∧
        (∀ (Z : Inner.Any.Digested) s, Z.M = c.2.rm β s → Top.Any.Stacked Z p.MU p.M x.cz (keyOf L)) ∧
        MessageClaim.KeyOk p.MU c.1.n p.ly.mu p.ly.sl p.ly.cut (keyOf L) ∧
        ∀ gm st (P : ℕ → E4),
          (p.sys gm (mats L) st).tab P = ClaimFold.entrySum p.MU p.M (keyOf L) fun i => P i

end Aggregate.Iop.Fidelity.Stack.Any
