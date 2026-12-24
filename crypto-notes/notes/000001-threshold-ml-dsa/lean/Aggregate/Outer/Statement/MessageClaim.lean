import Aggregate.Outer.Statement.ClaimFold
/-! # The message tables and the sixth claim of each inner proof

This module defines the message words of a message list, its code, the message table of an inner proof, the function
`MM` and the extension Msg of the message tables as a list of entries at table 14 (sections 7 and 8 of specs/moraine-two-layer.md,
section 8 of specs/aggregate-proof-system.md). The message table has 16 spare rows and the listed layouts are those of
the ring digest, as in section 1 of specs/two-layer-variants.md. The module also defines the six claims that an inner
proof's verifier leaves, placed at points of the stacked tables. The statements claim that the code determines the
message list, that the sixth claim holds on Tab + Msg exactly if `Mv` equals `MM`, and that Msg has its closed form.
They also claim
that the listed layouts meet the bounds. -/

open Finset Aggregate.Iop.ClaimFold

namespace Aggregate.Iop.MessageClaim

/-- A byte, as a number below 256. -/
abbrev Octet := Fin 256
/-- A word of 64 bits. -/
abbrev W := BitVec 64

/-- Reads a list of bytes as one little-endian word: byte i has weight 256^i, and the sum is taken modulo 2^64. -/
def leWord (c : List Octet) : W := BitVec.ofNat 64 (∑ i ∈ Finset.range c.length, (c.getD i 0).val * 256 ^ i)

/-- Cuts a list of bytes into runs of eight and reads each run as a little-endian word. The last word is filled with zero
bytes. -/
def chunks8 : List Octet → List W
  | [] => []
  | b :: rest => leWord ((b :: rest).take 8) :: chunks8 ((b :: rest).drop 8)
termination_by m => m.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Pads a message for the sponge, to 72 bytes if it has at most 71 bytes and to 208 bytes if it has 72 to 207. The
message is followed by the byte 0x1F and zeros, and 0x80 is XORed into the last byte. -/
def msgPad (m : List Octet) : List Octet :=
  let n := (64 + m.length + 1 + 135) / 136 * 136 - 64
  (List.range n).map fun p => Fin.ofNat 256
    ((if p < m.length then (m.getD p 0).val else if p = m.length then 0x1f else 0) ^^^ (if p + 1 = n then 0x80 else 0))

/-- The 27 words words(M') of the message `m`. Words 0 to 25 are the bytes of `msgPad m` as little-endian words, filled
with zero words or cut to 26. Word 26 is all ones if the message has more than 71 bytes, and zero otherwise. -/
def selWords (m : List Octet) : List W :=
  let w := chunks8 (msgPad m)
  (w ++ List.replicate (26 - w.length) 0).take 26 ++ [if 71 < m.length then BitVec.allOnes 64 else 0]

/-- Word `i` of `words(M')` for the message `m`, or zero past the end. -/
def sw (m : List Octet) (i : ℕ) : W := (selWords m).getD i 0

/-- A message list: the messages of an inner proof's set offsets, in rising order of offset. -/
abbrev MsgList := List (List Octet)

/-- The message of row `j` of the message table. Rows below 16 hold the first message, and row `j` from 16 on holds
message `j - 16` of the list, counted from 0. Rows past the end get the empty message. -/
def msgOf (R : MsgList) (j : ℕ) : List Octet := R.getD (if j < 16 then 0 else j - 16) []

/-- Word `i` of row `j` of the message table of the list `R`. The word is `words` of the row's message for rows below 16
plus the list's length, and zero above. -/
def word (R : MsgList) (j i : ℕ) : W := if j < 16 + R.length then sw (msgOf R j) i else 0

/-- Cuts a message list into longest runs of equal messages, in order. Each run is given as its count and its message. -/
def runs : MsgList → List (ℕ × List Octet)
  | [] => []
  | m :: R =>
    match runs R with
    | (r, m') :: rest => if m = m' then (r + 1, m) :: rest else (1, m) :: (r, m') :: rest
    | [] => [(1, m)]

/-- The code of a message list. Each run gives the word `rl + 2^16 L`, for `rl` messages of `L` bytes, followed by the
message in little-endian words filled with zero bytes. -/
def code (R : MsgList) : List W :=
  (runs R).flatMap fun x => BitVec.ofNat 64 (x.1 + 2 ^ 16 * x.2.length) :: chunks8 x.2

/-- A message list fits if it has fewer than 2^16 messages and each message has at most 207 bytes. -/
def Fits (R : MsgList) : Prop := R.length < 2 ^ 16 ∧ ∀ m ∈ R, m.length ≤ 207

section Tables
variable {E : Type} [Field E]

/-- eq(x, j) on `n` coordinates: the product over i < n of `x i` if bit i of `j` is set, and of 1 - `x i` otherwise. -/
def eqN (n : ℕ) (x : ℕ → E) (j : ℕ) : E := ∏ i ∈ Finset.range n, if j.testBit i then x i else 1 - x i

/-- The multilinear extension at `x` of a table `f` of 2^n entries: the sum over j < 2^n of eq(x, j) `f j`. -/
def ext (n : ℕ) (f : ℕ → E) (x : ℕ → E) : E := ∑ j ∈ Finset.range (2 ^ n), eqN n x j * f j

/-- The coordinate `cr` of message word `i` in the inner proof's table `T`: 1 for the words 0 to 25 and 0 for word 26. -/
def crOf (i : ℕ) : ℕ := if i < 26 then 1 else 0
/-- The coordinate `idx` of message word `i` in the inner proof's table `T`: 8 + i for i < 9, 23 + i for 9 <= i < 26, and
2 for i = 26. -/
def idxOf (i : ℕ) : ℕ := if i < 9 then 8 + i else if i < 26 then 23 + i else 2

/-- The value at `zc` of one row of the message table, given by its 27 words `w`. Each set bit b of word i adds eq(zc, b +
64 cr + 128 idx) on 20 coordinates, with `cr` and `idx` those of word i. -/
def msgAt (w : ℕ → W) (zc : ℕ → E) : E :=
  ∑ i ∈ Finset.range 27, ∑ b ∈ Finset.range 64,
    if (w i).getLsbD b then eqN 20 zc (b + 64 * crOf i + 128 * idxOf i) else 0

/-- `MM(zo, zc)` for a message table of 2^ln rows: the multilinear extension in `zo` over the rows j of the value `msgAt`
of row j at `zc`. -/
def MM (ln : ℕ) (tab : ℕ → ℕ → W) (zo zc : ℕ → E) : E := ext ln (fun j => msgAt (tab j) zc) zo

/-- The entries of the extension Msg of the message tables of `k` inner proofs. Each set bit b of word i in row j of proof
c's table gives the entry 1 at table 14, selector b / 16, row (b mod 16) + 16 cr + 32 idx and column c + 4 j. No other
entry is listed. -/
def mtEntries (ln k : ℕ) (tab : ℕ → ℕ → ℕ → W) : List (Entry E) :=
  (List.range k).flatMap fun c => (List.range (2 ^ ln)).flatMap fun j =>
    (List.range 27).flatMap fun i => ((List.range 64).filter fun b => (tab c j i).getLsbD b).map fun b =>
      ⟨14, b / 16, b % 16 + 16 * crOf i + 32 * idxOf i, c + 4 * j, 1⟩

/-- Assembles a point of `MU + M + 6` coordinates from its parts, in order. The column part `col` has `MU` coordinates,
the row part `row` has `M`, the selector `sel` has 2 and the table part `ty` has 4. -/
def point (MU M : ℕ) (col row sel ty : ℕ → E) (x : Fin (MU + M + 6)) : E :=
  if x.val < MU then col x.val else if x.val < MU + M then row (x.val - MU)
  else if x.val < MU + M + 2 then sel (x.val - (MU + M)) else ty (x.val - (MU + M + 2))

/-- The first `n` coordinates of `x`, followed by zeros. -/
def pad (n : ℕ) (x : ℕ → E) (i : ℕ) : E := if i < n then x i else 0

/-- Coordinate `i` of the number `t` as a field element: bit i of t, with the lowest bit first. -/
def bits (t i : ℕ) : E := bit (t.testBit i)

/-- The row part taken from `zc = (b', c, idx)`, where `b'` has six coordinates. It is `b'_0` to `b'_3` followed by `c`
and `idx`. -/
def rowOf (zc : ℕ → E) (i : ℕ) : E := if i < 4 then zc i else zc (i + 2)

/-- The selector taken from `zc`: the coordinates `b'_4` and `b'_5`. -/
def selOf (zc : ℕ → E) (i : ℕ) : E := zc (4 + i)

/-- What an inner proof's verifier leaves: `zo` and `zc` are the point of the claim on the message table, `col₁` is the
column part of the first claim, and `lam` is the draw lb. For i from 1 to 4, `col i`, `row i` and `sel i` are the
parts of the claims on the wirings gamma, beta, alpha and on the table omega. The field `v` holds the values of the
first five claims, and `Mv` is the value of the claim on the message table. -/
structure InnerClaims (E : Type) where
  (zo zc col₁ : ℕ → E)
  lam : E
  (col row sel : ℕ → ℕ → E)
  v : ℕ → E
  Mv : E

/-- Claim `i` of inner proof `c` as a point and a value, for i < 6; every row part keeps its first 18 coordinates, with
zeros above. Claim 0 has the first `Cz` coordinates of `col₁` then zeros as column part, row part and selector from
`zc`, table coordinates (`lam`, 0, 0, 1) and value `v 0`. Claims 1 to 4 have `col i` cut to `Cz` coordinates, `row i`,
`sel i`, table i + 9 and value `v i`, and claim 5 has column part (the two bits of `c`, the first ln coordinates of
`zo`, zeros), the row part and selector from `zc`, table 14 and value `Mv`. -/
def claim (MU M Cz ln c : ℕ) (L : InnerClaims E) (i : ℕ) : (Fin (MU + M + 6) → E) × E :=
  if i = 0 then
    (point MU M (pad Cz L.col₁) (pad 18 (rowOf L.zc)) (selOf L.zc)
      (fun b => if b = 0 then L.lam else bits 8 b), L.v 0)
  else if i < 5 then
    (point MU M (pad Cz (L.col i)) (pad 18 (L.row i)) (L.sel i) (bits (8 + 2 + (i - 1))), L.v i)
  else
    (point MU M (pad (ln + 2) fun b => if b < 2 then bits c b else L.zo (b - 2))
      (pad 18 (rowOf L.zc)) (selOf L.zc) (bits 14), L.Mv)

/-- The conditions on the list `key` of entries of a system's stacked tables, with layout words `mu`, `sl` and `cut`. They
ask for `mu` <= `MU` and 2^(ln + 2) <= 2^mu - cut - 2^sl. Every entry must lie in a table below 16, and each entry of
table 14 must sit in column 2^mu - cut - 2^sl. -/
def KeyOk (MU ln mu sl cut : ℕ) (key : List (Entry E)) : Prop :=
  mu ≤ MU ∧ 2 ^ (ln + 2) ≤ 2 ^ mu - cut - 2 ^ sl ∧
    ∀ a ∈ key, a.ty < 16 ∧ (a.ty = 14 → a.y = 2 ^ mu - cut - 2 ^ sl)

/-- The table that the fold of claims is checked against, at the point `x`. It is Tab + Msg: the sum over the entries of
`key` plus the sum over the entries of the message tables of `k` inner proofs. -/
def table (MU M ln k : ℕ) (key : List (Entry E)) (tab : ℕ → ℕ → ℕ → W)
    (x : Fin (MU + M + 6) → E) : E :=
  entrySum MU M key x + entrySum MU M (mtEntries ln k tab) x

end Tables

/-- Claims that the code determines the message list. Two message lists that both fit and have the same code are equal. -/
def CodeStmt : Prop := ∀ R R' : MsgList, Fits R → Fits R' → code R = code R' → R = R'

/-- Claims how each claim of inner proof `c` behaves on Tab + Msg, over any field of characteristic 2 and for any message
tables. The hypotheses are k <= 4, c < k, ln + 2 <= `Cz` <= `MU`, 18 <= `M` and `KeyOk`. Under them, the sixth claim
holds exactly if `Mv` equals `MM` of proof c's table at (`zo`, `zc`). Each of the first five claims holds on Tab + Msg
exactly if it holds on Tab alone. All six points carry the constants of the fixed coordinates. -/
def ClaimStmt : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (MU M Cz ln k mu sl cut : ℕ) (key : List (Entry E))
    (tab : ℕ → ℕ → ℕ → W) (c : ℕ) (L : InnerClaims E),
    k ≤ 4 → c < k → ln + 2 ≤ Cz → Cz ≤ MU → 18 ≤ M → KeyOk MU ln mu sl cut key →
    (Holds (table MU M ln k key tab) (claim MU M Cz ln c L 5) ↔ L.Mv = MM ln (tab c) L.zo L.zc) ∧
    (∀ i < 5, Holds (table MU M ln k key tab) (claim MU M Cz ln c L i) ↔
      Holds (entrySum MU M key) (claim MU M Cz ln c L i)) ∧
    ∀ i < 6, Held (zOf MU M Cz) (claim MU M Cz ln c L i).1

/-- Claims the closed form of Msg that a verifier evaluates, over any field of characteristic 2 and for any message
tables. The hypotheses are k <= 4, ln + 2 <= `MU` and 18 <= `M`. At the point (col, row, sel, ty) the sum over
`mtEntries` equals F times the sum over c < k of eq(col[0..2], c) MM_c(col[2..], (row[0..4], sel, row[4..])). Here F
is eq(ty, 14) times the product of (1 + col i) for ln + 2 <= i < MU and of (1 + row i) for 18 <= i < M. -/
def ClosedStmt : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (MU M ln k : ℕ) (tab : ℕ → ℕ → ℕ → W) (col row sel ty : ℕ → E),
    k ≤ 4 → ln + 2 ≤ MU → 18 ≤ M →
    entrySum MU M (mtEntries ln k tab) (point MU M col row sel ty) =
      eqN 4 ty 14 * (∏ i ∈ Ico (ln + 2) MU, (1 + col i)) * (∏ i ∈ Ico 18 M, (1 + row i)) *
        ∑ c ∈ range k, eqN 2 col c * MM ln (tab c) (fun i => col (2 + i))
          fun i => if i < 4 then row i else if i < 6 then sel (i - 4) else row (i - 2)

/-- The six pinned layouts, each given as the tuple (`MU`, `M`, `Cz`, `ln`, `mu`, `sl`, `cut`). There are two rows for
each size class, with `ln` equal to 8, 10 or 12. `Cz` is the count of leading column coordinates that stay free in the
fold of claims. -/
def pins : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(20, 18, 19, 8, 20, 8, 393216), (22, 21, 19, 8, 22, 9, 1572864),
   (20, 19, 19, 10, 20, 8, 294912), (22, 21, 19, 10, 22, 9, 1179648),
   (21, 19, 21, 12, 20, 9, 131072), (22, 21, 21, 12, 22, 10, 589824)]

/-- `PinsStmt` claims that every tuple in `pins` satisfies `ln + 2 <= Cz`, `Cz <= MU`, `18 <= M` and `mu <= MU`. It also
claims 2^(ln + 2) <= 2^mu - cut - 2^sl, which is the test in `KeyOk` that keeps the one entry of the unused table 14
away from the sixth claims. Finally it claims 2^ln - 16 < 2^16, so a message list of at most 2^ln - 16 messages has
fewer than 2^16 messages. -/
def PinsStmt : Prop :=
  ∀ MU M Cz ln mu sl cut : ℕ, (MU, M, Cz, ln, mu, sl, cut) ∈ pins →
    ln + 2 ≤ Cz ∧ Cz ≤ MU ∧ 18 ≤ M ∧ mu ≤ MU ∧ 2 ^ (ln + 2) ≤ 2 ^ mu - cut - 2 ^ sl ∧
      2 ^ ln - 16 < 2 ^ 16

end Aggregate.Iop.MessageClaim
