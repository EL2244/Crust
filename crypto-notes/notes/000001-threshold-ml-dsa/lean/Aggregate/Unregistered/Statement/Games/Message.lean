import Aggregate.Outer.Statement.MessageClaim
import Aggregate.Unregistered.Statement.Key.Link
/-! # The claims of a fold with record tables

This module defines the claims of a fold for unregistered keys in which each inner proof leaves seven claims. Six claims
lie on the system's tables, as at the end of section 5 of specs/unregistered-keys.md. The seventh is the
value of the record table of section 4, placed at table 14 of the stack, whereas section 6 of that specification keeps
this value out of the fold and folds 6 k claims. `SixthKStmt` says when each claim is true, and that its point has the constants that the fold of section 8 of
specs/aggregate-proof-system.md fixes. -/
open Aggregate.Iop.ClaimFold

open Finset Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

namespace Aggregate.Circuit.Unregistered.Gm

section Defs
variable {E : Type} [Field E]

/-- The record tables of the lists `L c`, for `c < k`, as entries of the stack of tables. For each slot `j < 2^n` and each
address `a` in `pubAt`, there is one entry in table 14, matrix 0, row `a` and column `c + 4 * j`. Its value is the
public word `slotWord (L c) j a`, read as a field element by `wordEl X`. -/
def ptList (X : E) (n k : ℕ) (L : ℕ → List Row) : List (Entry E) :=
  (List.range k).flatMap fun c => (List.range (2 ^ n)).flatMap fun j =>
    pubAt.map fun a => ⟨14, 0, a, c + 4 * j, wordEl X (slotWord (L c) j a)⟩

/-- The function on which the fold tests its claims. At the point `x` it adds the extension Tab of the system's entries
`key` and the extension of the record tables `ptList X n k L`. -/
def tableK (MU M : ℕ) (key : List (Entry E)) (X : E) (n k : ℕ) (L : ℕ → List Row)
    (x : Fin (MU + M + 6) → E) : E :=
  entrySum MU M key x + entrySum MU M (ptList X n k L) x

/-- What the verifier of one inner proof leaves: `pS` and `pJ` are the bit point and the word point of the linear check,
`zc` is the point of the closing rounds, and `lam` is the challenge that weighs tables 8 and 9. The fields `col`,
`row` and `sel` give the column part, row part and matrix coordinates of the claims on gamma, beta, alpha and omega at
the claim numbers 2 to 5, and `v` gives the values of claims 0 to 5. The fields `cs` and `cw` are the slot point and
the address point of link 3, and `Pv` is the claimed value of the record table there. -/
structure InnerK (E : Type) where
  (pS pJ zc : ℕ → E)
  lam : E
  (col row sel : ℕ → ℕ → E)
  v : ℕ → E
  (cs cw : ℕ → E)
  Pv : E

/-- Coordinate `i` of the column part of the claim on the signature circuit. It lists the 6 coordinates of `pS`, then
coordinates 0 to 7 and 12 to 16 of `pJ`. It is 0 from index 19 on. -/
def colS (L : InnerK E) (i : ℕ) : E :=
  if i < 6 then L.pS i else if i < 14 then L.pJ (i - 6) else if i < 19 then L.pJ (i - 14 + 12) else 0

/-- Coordinate `i` of the column part of the claim on the block circuit. It lists the 6 coordinates of `pS`, then
coordinates 0 to 6 and 12 to 16 of `pJ`. It is 0 at index 18 and 1 from index 19 on, and `claimK` keeps only the first
20 coordinates. -/
def colB (L : InnerK E) (i : ℕ) : E :=
  if i < 6 then L.pS i else if i < 13 then L.pJ (i - 6) else if i < 18 then L.pJ (i - 13 + 12)
  else if i = 18 then 0 else 1

/-- Claim `i` of inner proof `c` as a point and a value, where claims 0 and 1 take `colS L` or `colB L` filled with zeros
from 20 on as column part, the row part of `L.zc` filled with zeros from 18 on, the matrix coordinates of `L.zc`, the
table coordinates (`L.lam`, 0, 0, 1) and the value `L.v i`. Claims 2 to 5 (gamma, beta, alpha, omega) lie on tables 10
to 13, with `L.col i` filled with zeros from `Cz` on, `L.row i` filled with zeros from 18 on, the matrix coordinates
`L.sel i` and the value `L.v i`. For `i` from 6 on it is the claim on the record table, with the point `claimAt n c
L.cs L.cw` in table 14 and the value `L.Pv`. -/
def claimK (MU M Cz n c : ℕ) (L : InnerK E) (i : ℕ) : (Fin (MU + M + 6) → E) × E :=
  if i < 2 then
    (point MU M (pad 20 (if i = 0 then colS L else colB L)) (pad 18 (Iop.MessageClaim.rowOf L.zc)) (selOf L.zc)
      (fun b => if b = 0 then L.lam else bits 8 b), L.v i)
  else if i < 6 then
    (point MU M (pad Cz (L.col i)) (pad 18 (L.row i)) (L.sel i) (bits (8 + 2 + (i - 2))), L.v i)
  else
    (point MU M (claimAt n c L.cs L.cw).col (claimAt n c L.cs L.cw).row (claimAt n c L.cs L.cw).sel
      (claimAt n c L.cs L.cw).ty, L.Pv)

end Defs

/-- Take a field of characteristic 2 with `k ≤ 4`, `c < k`, `n + 2 ≤ Cz`, `20 ≤ Cz`, `Cz ≤ MU` and `18 ≤ M`, and let the
system's entries `key` pass the test `KeyOk MU n mu sl cut`. Claim 6 of inner proof `c` is true on `tableK` exactly if
`lf.Pv` equals `pt X n (L c) lf.cs lf.cw`, the value of the record table of list `c`. Each of claims 0 to 5 is true on
`tableK` exactly if it is true on the extension Tab of `key` alone. The point of each of the seven claims has the
constants of `zOf MU M Cz` at the fixed coordinates of the fold. -/
def SixthKStmt : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (X : E) (MU M Cz n k mu sl cut : ℕ) (key : List (Entry E))
    (L : ℕ → List Row) (c : ℕ) (lf : InnerK E),
    k ≤ 4 → c < k → n + 2 ≤ Cz → 20 ≤ Cz → Cz ≤ MU → 18 ≤ M → KeyOk MU n mu sl cut key →
    (Iop.ClaimFold.Holds (tableK MU M key X n k L) (claimK MU M Cz n c lf 6) ↔ lf.Pv = pt X n (L c) lf.cs lf.cw) ∧
    (∀ i < 6, Iop.ClaimFold.Holds (tableK MU M key X n k L) (claimK MU M Cz n c lf i) ↔
      Iop.ClaimFold.Holds (entrySum MU M key) (claimK MU M Cz n c lf i)) ∧
    ∀ i < 7, Held (zOf MU M Cz) (claimK MU M Cz n c lf i).1

end Aggregate.Circuit.Unregistered.Gm
