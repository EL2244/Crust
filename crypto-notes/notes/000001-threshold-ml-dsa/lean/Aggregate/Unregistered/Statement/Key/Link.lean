import Aggregate.Circuit.Statement.MessageRows
import Aggregate.Unregistered.Statement.Key.Wide
/-! # Link 3 and the record table

This module defines both sides of link 3 of the inner verifier for unregistered keys, the weights of that link and the
record table RT (sections 4 and 5 of specs/unregistered-keys.md). A word is read in a ring `E` as the sum
of bit_b X^b, `z j` gives the words of slot j, and `eqN n x j` is eq(x, j) on n coordinates. The statements claim that
the address sets are well formed, that the link is complete and sound, and that the weights and the table have closed
forms in characteristic 2. The module also places the record tables of up to four lists at table 14 of the stack,
although the fold of the specification takes no claim on them. -/
open Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN ext Point Entry weigh mstarAt Apart)

/-- A record, as a function from a place to the word at that place. A record has 252 places: the 244 words of the key,
then the 8 words of mu. -/
abbrev Row := ℕ → W

/-- The public value P_j[a] of slot `j` at address `a`. Slot 16 + i takes `pubWord` of record i of the list. A slot below
16 or past the end of the list takes zero at every address. -/
def slotWord (rows : List Row) (j a : ℕ) : W :=
  if 16 ≤ j then (rows[j - 16]?.map fun row => pubWord row a).getD 0 else 0

section
variable {E : Type} [CommRing E]

/-- The word `w` as an element of `E`: the sum of X^b over the set bits b of `w`. -/
def wordEl (X : E) (w : W) : E := ∑ b ∈ range 64, el (w.getLsbD b) * X ^ b

/-- The left side of link 3 at the slot point `cs` (`n` coordinates) and the address point `cw` (13 coordinates). Slot j
has the weight eq(cs, j). It contributes eq(cw, a) times its word at a for each address a of `pubAt`, and eq(cw, d)
times the sum of the copy and its source for each copy at address d. -/
def linkSum (X : E) (n : ℕ) (z : ℕ → ℕ → W) (cs cw : ℕ → E) : E :=
  ∑ j ∈ range (2 ^ n), eqN n cs j *
    ((pubAt.map fun a => eqN 13 cw a * wordEl X (z j (wordAt a))).sum +
      (copies.map fun p => eqN 13 cw p.1 * (wordEl X (z j (wordAt p.1)) + wordEl X (z j (wordAt p.2)))).sum)

/-- The record table RT(cs, cw) of one list. It sums eq(cs, j) eq(cw, a) P_j[a] over the slots j < 2^n and the addresses a
of `pubAt`, with P_j[a] given by `slotWord`. -/
def pt (X : E) (n : ℕ) (rows : List Row) (cs cw : ℕ → E) : E :=
  ∑ j ∈ range (2 ^ n), eqN n cs j * (pubAt.map fun a => eqN 13 cw a * wordEl X (slotWord rows j a)).sum

/-- The weight om[a] of link 3 at address `a`. It is eq(cw, a) if `a` lies in `pubAt`, plus eq(cw, d) for each copy at
address d whose own address or whose source is `a`. -/
def wordWeight (cw : ℕ → E) (a : ℕ) : E :=
  (if a ∈ pubAt then eqN 13 cw a else 0) +
    (copies.map fun p => (if p.1 = a then eqN 13 cw p.1 else 0) + if p.2 = a then eqN 13 cw p.1 else 0).sum

/-- A closed form for the weight of link 3 at the 6 bit coordinates `ps` and the 13 address coordinates `pj`. It is the
product over k < 6 of 1 + ps_k (1 + X^(2^k)), times `rho` plus cw_12 pj_12 times the sum of `own`, `src` and `mu`. The
part `rho` covers lane 30, `own` the public words and copies of lane 31 in the blocks k + 8 y with k < 6, `src` the
sources, and `mu` the words of mu. -/
def closedWeight (X : E) (cw ps pj : ℕ → E) : E :=
  let eq1 := fun a b : E => 1 + a + b
  let zero := fun a b : E => 1 + a + b + a * b
  let e := fun i => eq1 (cw i) (pj i)
  let o := fun i => cw i * pj i
  let z := fun i => zero (cw i) (pj i)
  let six := fun a0 a1 a2 b0 b1 b2 : E => eq1 a0 b0 * (eq1 a1 b1 * eq1 a2 b2 + a1 * b1 * (a2 * b2))
  let top := o 8 * o 9 * (o 10 * o 11)
  let rho := e 0 * e 1 * e 2 * o 3 * (o 4 * o 5 * o 6) * (e 7 * (e 8 * e 9 * e 10 * e 11 + top)) * z 12
  let own := (e 0 * e 1 * e 2 * e 3 * e 4 * o 5 + e 0 * e 1 * o 2 * o 3 * o 4 * z 5) * o 6 *
    six (cw 7) (cw 8) (cw 9) (pj 7) (pj 8) (pj 9) * (e 10 * e 11)
  let most := eq1 (cw 0) (pj 2) * eq1 (cw 1) (pj 3) * eq1 (cw 2) (pj 4) *
    (eq1 (cw 3) (pj 5) * eq1 (cw 4) (pj 6) + cw 3 * pj 5 * (cw 4 * pj 6))
  let at23 := cw 0 * pj 2 * (cw 1 * pj 3) * (cw 2 * pj 4) * zero (cw 3) (pj 5) * (cw 4 * pj 6)
  let src := cw 5 * cw 6 * pj 8 * pj 9 * (most + at23) * six (cw 7) (cw 8) (cw 9) (pj 7) (pj 10) (pj 11) *
    (eq1 (cw 10) (pj 0) * eq1 (cw 11) (pj 1))
  let mu := e 0 * e 1 * e 2 * z 3 * (o 4 * o 5 * o 6) * o 7 * top
  (∏ k ∈ range 6, (1 + ps k * (1 + X ^ 2 ^ k))) * (rho + o 12 * (own + src + mu))

/-- The weight of word `x` of a record in the record table, where coordinates 0 to 6 of `cw` are the step, 7 to 11 the
block and 12 the lane. A word x < 4 of rho has the sum of eq(cw, a) over its addresses at step 120 + x of lane 30 in
the blocks below 30. Word 4 + 40 k + 10 y + e has eq at lane 31, block k + 8 y and step 92 + e (e < 4) or 115 + e, and
word 244 + i has eq at lane 31, block 31 and step 112 + i. -/
def rowWeight (cw : ℕ → E) (x : ℕ) : E :=
  let step := eqN 7 cw
  let block := eqN 5 fun i => cw (7 + i)
  if x < 4 then (∑ b ∈ range 30, (1 + cw 12) * block b) * step (120 + x)
  else if x < 244 then
    cw 12 * block ((x - 4) / 10 / 4 + 8 * ((x - 4) / 10 % 4)) *
      step (if (x - 4) % 10 < 4 then 92 + (x - 4) % 10 else 115 + (x - 4) % 10)
  else cw 12 * block 31 * step (112 + (x - 244))
/-- The part of the record table that is the same for every record. It sums eq(cw, a) times the word `indexWord b` over
the blocks b < 30, where a is the address at lane 30, block b and step 124. -/
def alike (X : E) (cw : ℕ → E) : E :=
  (∑ b ∈ range 30, (1 + cw 12) * eqN 5 (fun i => cw (7 + i)) b * wordEl X (indexWord b)) * eqN 7 cw 124

/-- The record tables of the lists `L c`, for c < `k`, placed in the stack of tables and evaluated at the point `Q`. The
value P_j[a] of list c stands in table 14 at selector 0, row a and column c + 4 j, for j < 2^n and a in `pubAt`. -/
def ptAt (X : E) (MU M n k : ℕ) (L : ℕ → List Row) (Q : Point E) : E :=
  ∑ c ∈ range k, ∑ j ∈ range (2 ^ n), (pubAt.map fun a => weigh MU M Q 14 0 a (c + 4 * j) * wordEl X (slotWord (L c) j a)).sum

/-- The point of the stack for the record table of list `c` at `cs` and `cw`. Its column part is the two low bits of `c`,
the `n` coordinates of `cs`, then zeros, and its row part is the 13 coordinates of `cw`, then zeros. Its selector is
zero, and its table coordinates are the bits of 14. -/
def claimAt (n c : ℕ) (cs cw : ℕ → E) : Point E where
  col i := if i < 2 then el (c.testBit i) else if i < n + 2 then cs (i - 2) else 0
  row i := if i < 13 then cw i else 0
  sel _ := 0
  ty i := el ((14 : ℕ).testBit i)

end

/-- In each slot j < 2^n, the word at each address of `pubAt` equals the value `slotWord rows j a`, and each copy equals
its source. -/
def AllHold (n : ℕ) (rows : List Row) (z : ℕ → ℕ → W) : Prop :=
  ∀ j < 2 ^ n, (∀ a ∈ pubAt, z j (wordAt a) = slotWord rows j a) ∧ ∀ p ∈ copies, z j (wordAt p.1) = z j (wordAt p.2)

/-- No address occurs twice among `pubAt`, the copies and their sources. There are 560 public addresses and 552 copies,
and all these addresses and the sources lie below 2^13. For each record, `spreadRow` names no address twice, and each
address that it names lies in `pubAt`. If `AllHold n rows z` is true, then `Holds` is true of record i and the words
of slot 16 + i, for each place i of the list with 16 + i < 2^n. -/
def LinkSets : Prop :=
  (pubAt ++ copies.map (·.1) ++ copies.map (·.2)).Nodup ∧ pubAt.length = 560 ∧ copies.length = 552 ∧
  (∀ a ∈ pubAt ++ copies.map (·.1) ++ copies.map (·.2), a < 2 ^ 13) ∧
  (∀ row, ((spreadRow row).map (·.1)).Nodup ∧ ∀ p ∈ spreadRow row, p.1 ∈ pubAt) ∧
  ∀ n rows z, AllHold n rows z → ∀ i (h : i < rows.length), 16 + i < 2 ^ n → Holds rows[i] (z (16 + i))

/-- Let `E` be a field of characteristic 2. If `AllHold n rows z` is true, then `linkSum` equals `pt` at all points `cs`
and `cw`. Suppose instead that `AllHold n rows z` fails and that `wordEl X` is injective. Then the two sides agree for
fewer than 2^(13 + n) values u, at the points cw_i = u^(2^i) and cs_i = u^(2^(13 + i)). -/
def LinkSound : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (X : E) (n : ℕ) (rows : List Row) (z : ℕ → ℕ → W),
    (AllHold n rows z → ∀ cs cw, linkSum X n z cs cw = pt X n rows cs cw) ∧
    (Function.Injective (wordEl X) → ¬ AllHold n rows z →
      ∃ S : Finset E, S.card < 2 ^ (13 + n) ∧ ∀ u,
        linkSum X n z (fun i => u ^ 2 ^ (13 + i)) (fun i => u ^ 2 ^ i) =
          pt X n rows (fun i => u ^ 2 ^ (13 + i)) (fun i => u ^ 2 ^ i) → u ∈ S)

/-- Let `E` be a commutative ring of characteristic 2. The value `linkSum` is a sum over slots j < 2^n, addresses a < 2^13
and bits b < 64, in which bit b of the word of slot j at address a has the weight eq(cs, j) times `wordWeight cw a`
times X^b. The value `closedWeight X cw ps pj` is the multilinear extension of the weights `wordWeight cw a` times
X^b, taken at `ps` in b and at `pj` in a. -/
def LinkWeights : Prop := ∀ (E : Type) [CommRing E] [CharP E 2] (X : E) (cw : ℕ → E),
  (∀ n z cs, linkSum X n z cs cw = ∑ j ∈ range (2 ^ n), ∑ a ∈ range (2 ^ 13), ∑ b ∈ range 64,
    eqN n cs j * (wordWeight cw a * X ^ b) * el ((z j (wordAt a)).getLsbD b)) ∧
  ∀ ps pj, closedWeight X cw ps pj = Rounds.Circ.Slot.Each.ext 13 (fun a => Rounds.Circ.Slot.Each.ext 6 (fun b => wordWeight cw a * X ^ b) ps) pj

/-- Let `E` be a commutative ring of characteristic 2, with k <= 4, n + 2 <= `MU` and 13 <= `M`. For c < k and entries `T`
with `Apart MU n T`, which keeps the entries of table 14 in columns from 2^(n + 2) on, the extension Tab of `T`
(`mstarAt`) plus `ptAt` at `claimAt n c cs cw` equals `pt` of list c at `cs` and `cw`. The value `ptAt` is zero at
each point whose table coordinates 1 to 3 are those bits of some t from 8 to 13, whatever coordinate 0 is. At any
point, `ptAt` is eq(table, 14) eq(selector, 0), times 1 + col_i for n + 2 <= i < `MU` and 1 + row_i for 13 <= i < `M`,
times the sum over c < k of eq(col[0..2], c) times `pt` of list c at the columns from 2 on and the row part. If 16
plus the length of a list is at most 2^n, then `pt` is the sum over its records i of eq(cs, 16 + i) times the sum of
`alike` and the 252 products of `rowWeight` with the words of the record. -/
def PtForms : Prop := ∀ (E : Type) [CommRing E] [CharP E 2] (X : E) (MU M n k : ℕ) (L : ℕ → List Row),
  k ≤ 4 → n + 2 ≤ MU → 13 ≤ M →
  (∀ T : List (Entry E), Apart MU n T → ∀ c < k, ∀ cs cw,
    mstarAt MU M T (claimAt n c cs cw) + ptAt X MU M n k L (claimAt n c cs cw) = pt X n (L c) cs cw) ∧
  (∀ (Q : Point E) (t : ℕ), 8 ≤ t → t ≤ 13 → (∀ i, 1 ≤ i → i < 4 → Q.ty i = el (t.testBit i)) → ptAt X MU M n k L Q = 0) ∧
  (∀ Q : Point E, ptAt X MU M n k L Q =
    eqN 4 Q.ty 14 * eqN 2 Q.sel 0 * (∏ i ∈ Ico (n + 2) MU, (1 + Q.col i)) * (∏ i ∈ Ico 13 M, (1 + Q.row i)) *
      ∑ c ∈ range k, eqN 2 Q.col c * pt X n (L c) (fun i => Q.col (2 + i)) Q.row) ∧
  ∀ (rows : List Row) (cs cw : ℕ → E), 16 + rows.length ≤ 2 ^ n → pt X n rows cs cw =
    ∑ i ∈ range rows.length, eqN n cs (16 + i) *
      (∑ x ∈ range 252, rowWeight cw x * wordEl X (rows.getD i (fun _ => 0) x) + alike X cw)

/-- The four statements on link 3 and the record table hold together: `LinkSets`, `LinkSound`, `LinkWeights` and
`PtForms`. -/
def LinkStmt : Prop := LinkSets ∧ LinkSound ∧ LinkWeights ∧ PtForms

end Aggregate.Circuit.Unregistered
