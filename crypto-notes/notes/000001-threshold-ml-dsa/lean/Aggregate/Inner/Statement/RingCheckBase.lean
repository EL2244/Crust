import Aggregate.Inner.Statement.Count
import Aggregate.Inner.Statement.Equations
/-! # The ring check and link 1 of the inner proof: listings and statements

This module lists, as protocol trees, three parts of the inner proof with the ring digest (sections 5 and 7 of specs/aggregate-inner-proof.md, with the changes
in section 1 of specs/two-layer-variants.md): the ring check before the
sample of the oracle O2, the ring check after that sample, and link 1, which ties the digest words to the slot oracle.
It packs the values and challenges of the ring check into the clear items of each half, and it computes the opened
rows of the key table from the key rows of the shard. It defines the parameters of the ring check, their side
conditions, and the condition that each round's error after grinding is at most a given bound. It then states the
soundness of each part, the closed form of link 1's weight, and a control that only the tests of nonces stop an honest
prover in each part. -/
open Aggregate.Iop.Decode

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The parameters of the ring check. `n` is the count of slot bits, `t` the count of queries to the key table, and
`capLog` the log of its cap. `gW`, `gR`, `gSlot`, `gPhi`, `gReg` and `gRound` are the grinding bits before `wR` and
`tf`, before `r`, in each slot round, before `phi`, before the query words and `mu` (mq in the specification), and in
each round on keys. -/
structure FrontPins where
  (n t capLog gW gR gSlot gPhi gReg gRound : ℕ)

/-- The side conditions on the front's parameters that the proofs use. `p.n` is even, `p.n + 6` is at most 33, `p.capLog`
is at most 13, and the query count `p.t` is below 2^(`p.capLog` + 1). Each of the six grinding values is at most 56
bits. -/
def FrontPins.Ok (p : FrontPins) : Prop :=
  Even p.n ∧ p.n + 6 ≤ 33 ∧ p.capLog ≤ 13 ∧ p.t < 2 ^ (p.capLog + 1) ∧
    ∀ g ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], g ≤ 56

/-- Each round of the front has error at most `κ` after its nonce, where `pass g` is the chance of passing a nonce of `g`
bits. The rounds are charged max(33 `eps 0`, 27 `eps 1`) for `wR` with `tf`, 511 `eps 1` for `r`, max(3 `eps 0`, 2
`eps 1`) for a slot round, 17 `eps 0` for `phi` and 2 `eps 1` for a round on keys. The query words with `mq` are
charged ((64 2^`p.n` - 1) / (8192 times 512))^`p.t` + `p.t` `eps 1`. -/
def FrontPins.Lines (p : FrontPins) (κ : ℚ) : Prop :=
  max (33 * eps 0) (27 * eps 1) * pass p.gW ≤ κ ∧ 511 * eps 1 * pass p.gR ≤ κ ∧
    max (3 * eps 0) (2 * eps 1) * pass p.gSlot ≤ κ ∧ 17 * eps 0 * pass p.gPhi ≤ κ ∧
    2 * eps 1 * pass p.gRound ≤ κ ∧
    (((64 * 2 ^ p.n - 1) / (8192 * 512)) ^ p.t + p.t * eps 1) * pass p.gReg ≤ κ

/-- The message of `Both(a, b)`. It holds `a` values for half 0 and `b` values for half 1, each value as five words. -/
abbrev Read (K : Type) (a b : ℕ) : Type := (Fin a → Fin 5 → K) × (Fin b → Fin 5 → K)

/-- The record of the rounds run so far. For each coordinate index it holds the items that the round read and the
challenge that it drew. -/
abbrev Rounds (K : Type) : Type := (ℕ → Items K) × (ℕ → ℕ → K)

section Listing
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]

/-- The items of a `Both(a, b)` message. In half 0, item `j` is the `j`-th value for half 0, and in half 1 it is the
`j`-th value for half 1, which is zero from `b` on. -/
def Read.items {a b : ℕ} (m : Read K a b) : Items K :=
  fun π j => if π = 0 then point (point m.1 j) else point (point m.2 j)

/-- The protocol of `k` rounds on the coordinates `k - 1` down to 0. Each round reads a `Both(a, b)` message, grinds `g`
bits and draws a `ChalF` value of nine words. It records the read items and the draw at that coordinate in the state. -/
noncomputable def roundsTree (g a b : ℕ) : ℕ → Rounds K → Prot (Rounds K)
  | 0, s => ret s
  | k + 1, s => send (Read K a b) fun m => ground g (Fin 9 → K) fun x =>
      roundsTree g a b k (Function.update s.1 k m.items, Function.update s.2 k (point x))

/-- The clear items of each half up to `phi`, in the order of the run, without the bits of s that the specification lists
first. Item 0 is `wR`, items 1 to `n` are the draws of `tf`, the next 256 are the half's values of `mq` (quot in the
specification), the next is `r`, and each slot round from coordinate n - 1 down then gives three values and its
challenge. After the last round come 18 values of `v`, then `phi`, then zeros, and half 1 has zero for the third value
of each round and for the last seven values of `v`. -/
def packA (n : ℕ) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256) (r : Fin 9 → K)
    (s : Rounds K) (v : Read K 18 11) (phi : Fin 9 → K) : Items K := fun π i =>
  if i = 0 then point wR
  else if i ≤ n then point (point tf (i - 1))
  else if i < n + 257 then mq.items π (i - (n + 1))
  else if i = n + 257 then point r
  else if i < 5 * n + 258 then
    if (i - (n + 258)) % 4 = 3 then s.2 (n - 1 - (i - (n + 258)) / 4)
    else s.1 (n - 1 - (i - (n + 258)) / 4) π ((i - (n + 258)) % 4)
  else if i < 5 * n + 276 then v.items π (i - (5 * n + 258))
  else if i = 5 * n + 276 then point phi else 0

/-- The ring check up to the sample of the oracle O2. It grinds `gW` bits and draws `wR` and the `n` draws of `tf`, reads
the quotient `mq` as Both(256, 256), grinds `gR` bits and draws `r`, and runs `n` slot rounds of Both(3, 2) with
`gSlot` bits each. It then reads `v` as Both(18, 11), grinds `gPhi` bits, draws `phi`, and returns the items of
`packA`. -/
noncomputable def frontA (p : FrontPins) : Prot (Items K) :=
  ground p.gW ((Fin 9 → K) × (Fin p.n → Fin 9 → K)) fun d =>
  send (Read K 256 256) fun mq => ground p.gR (Fin 9 → K) fun r =>
  (roundsTree p.gSlot 3 2 p.n 0).bind fun s =>
  send (Read K 18 11) fun v => ground p.gPhi (Fin 9 → K) fun phi =>
  ret (packA p.n d.1 d.2 mq r s v phi)

end Listing

/-- Key column (c, h) of half `π` at the point `z`, modulo the half's prime. It is the sum, over offsets i < 2^n and k <
64, of coefficient 64 h + k of row `c` of the key at offset i, as given by `l.R`, times z^(64 i + k). -/
def keyCol (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (c h : ℕ) : ZMod (prime π) :=
  ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (l.R π i c (64 * h + k) : ZMod (prime π)) * z ^ (64 * i + k)

/-- The exponent of power column `j`. Columns 0 to 6 give `j + 1`, columns 7 to 13 give `8 (j - 6)`, the next `2^(n/2) -
1` give multiples of 64, and the rest give multiples of `2^(6 + n/2)`. -/
def powExp (n j : ℕ) : ℕ :=
  if j < 7 then j + 1 else if j < 14 then (j - 6) * 2 ^ 3
  else if j < 14 + (2 ^ (n / 2) - 1) then (j - 13) * 2 ^ 6
  else (j - 13 - (2 ^ (n / 2) - 1)) * 2 ^ (6 + n / 2)

/-- Value `i` of half `π` in a row of the key table at the point `z`. Values 0 to 127 are the key columns `(37 + i / 4, i
mod 4)`, the next `np n` are the power columns, and the rest are the key columns with `c < 37`, with `h` innermost. -/
def leafVal (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (i : ℕ) : ZMod (prime π) :=
  if i < 128 then keyCol l n π z (37 + i / 4) (i % 4)
  else if i < 128 + np n then z ^ powExp n (i - 128)
  else keyCol l n π z ((i - 128 - np n) / 4) ((i - 128 - np n) % 4)

/-- The positions of the queries to the key table, in the order of their draws. For `f` from `capLog` down to 0 with bit
`f` of `t` set, and for `y' < 2^f`, it takes `queryAt` of that family, member and drawn word. -/
def queryList (t capLog : ℕ) (wd : Query t capLog → Fin (2 ^ 64)) : List (ℕ × ℕ) :=
  (List.finRange (capLog + 1)).reverse.flatMap fun f : Fin (capLog + 1) =>
    (List.finRange (if t.testBit f then 2 ^ (f : ℕ) else 0)).map fun y =>
      queryAt f y.val (wd ⟨f, y⟩)

section ListingB
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The element of `K` whose coordinates in the basis `β` are the low 64 bits of `x`. -/
noncomputable def wordOf (x : ℕ) : K := ∑ z : Fin 64, if x.testBit z then β z else 0

/-- Word `w` of half `π` in the key table's row at position `x`. It packs values `2 w` and `2 w + 1` at the half's point
as least residues, the first in the low half-word. It is zero once `2 w` reaches `276 + np n` in half 0 or `128 + np
n` in half 1. -/
noncomputable def leafItem (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (w : ℕ) : K :=
  if 2 * w < (if π = 0 then 276 else 128) + np n then
    wordOf β ((leafVal l n π (regPoint π x) (2 * w)).val +
      2 ^ 32 * (leafVal l n π (regPoint π x) (2 * w + 1)).val)
  else 0

variable [Fintype K]

/-- The clear items of each half for the whole ring check, without the bits of s that the specification lists first. Below
`itemsA n` they are the items `t₀` of the first part, then come `mu` (mq in the specification), the half's words of
the `nq` rows at the positions `qs`, and each round on keys from coordinate n + 5 down with its two values and its
challenge. The last items are those of `fu`, which holds the values fs and us of the specification. -/
noncomputable def packB (l : Decode.InnerStmt) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
    (qs : List (ℕ × ℕ)) (s : Rounds K) (fu : Read K 2 2) : Items K := fun π i =>
  if i < itemsA n then t₀ π i
  else if i = 5 * n + 277 then point mu
  else if i < 5 * n + 278 + nq then leafItem β l n π (qs.getD (i - (5 * n + 278)) 0)
  else if i < 8 * n + 296 + nq then
    if (i - (5 * n + 278 + nq)) % 3 = 2 then s.2 (n + 5 - (i - (5 * n + 278 + nq)) / 3)
    else s.1 (n + 5 - (i - (5 * n + 278 + nq)) / 3) π ((i - (5 * n + 278 + nq)) % 3)
  else fu.items π (i - (8 * n + 296 + nq))

/-- The ring check after the sample of the oracle O2. It grinds `gReg` bits and draws the query words and `mu` (mq in the
specification), runs n + 6 rounds on keys of Both(2, 2) with `gRound` bits each, and reads `fu`, the values fs and us,
as Both(2, 2). It returns the items of `packB`, which computes the opened rows from the key rows of `l` at the queried
positions. -/
noncomputable def frontB (p : FrontPins) (l : Decode.InnerStmt) (t₀ : Items K) : Prot (Items K) :=
  ground p.gReg ((Query p.t p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) fun d =>
  (roundsTree p.gRound 2 2 (p.n + 6) 0).bind fun s =>
  send (Read K 2 2) fun fu =>
  ret (packB β l p.n p.t t₀ d.2 (queryList p.t p.capLog d.1) s fu)

end ListingB

/-- Word `x` of a plane block lies in a block of the set CB of the ring digest. This holds exactly when the block number x
div 16 lies in 7 to 14 or in 20 to 24. -/
def IsClear (x : ℕ) : Prop := x / 16 ∈ Icc 7 14 ∪ Icc 20 24

section LinkOne
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Link 1 at the challenge `u`, where `cw` has the nine coordinates u^(2^k) for k < 9 and `cs` the four coordinates
u^(2^(9 + k)) for k < 4. Its slot point is `cs` filled with zeros, and its weight on bit b < 64 of word `x` is eq(cw,
x) times basis element `b` of `β` if `IsClear x` holds, else zero. Its value is the sum, over spare slots k < 16 and
words x < 512 with `IsClear x`, of eq(cs, k) eq(cw, x) times the word `l.clear k x`. -/
noncomputable def linkAt (l : Decode.InnerStmt) (u : E) : Link E :=
  let cw : ℕ → E := fun k => u ^ 2 ^ k
  let cs : ℕ → E := fun k => u ^ 2 ^ (9 + k)
  { pl := fun k => if k < 4 then cs k else 0
    wt := fun b x => if h : b < 64 ∧ IsClear x then eqv 9 cw x * algebraMap K E (β ⟨b, h.1⟩) else 0
    val := ∑ k ∈ range 16, eqv 4 cs k * ∑ x ∈ range 512, eqv 9 cw x *
      if IsClear x then algebraMap K E (wordOf β (l.clear k x).toNat) else 0 }

/-- The protocol of link 1. It draws `u` in `E` and returns the link `linkAt` at `u`. -/
noncomputable def link1 [Fintype E] (l : Decode.InnerStmt) : Prot (Link E) :=
  draw E fun u => ret (linkAt β l u)

end LinkOne

/-- Soundness of `frontA`, the ring check up to `phi`. Take pins `p` that satisfy `p.Ok` and `p.Lines κ`, a bitmap of `l`
below `2 ^ p.n`, and `s` the count of used slots. Suppose the slots read from the table `a` fail the ring relation or
the digest relation of `l`. Then `frontA p` is doomed at error κ for the predicate `Middle`: a prover ends it in
`Middle` only through a draw that leaves the doomed set, and each draw does so with chance at most κ. -/
def FrontAStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (p : FrontPins) (l : Decode.InnerStmt) (lr0 s : ℕ) (κ : ℚ) (a : Tab K),
    p.Ok → p.Lines κ → l.bm ⊆ range (2 ^ p.n) → Count l p.n s →
    ¬ (l.Ring (slots β p.n lr0 a) ∧ l.DigestRows (slots β p.n lr0 a)) →
    Doomed (ENNReal.ofReal κ) (fun t => Middle β l p.n lr0 s t a) (frontA p)

/-- Soundness of `frontB`, the queries to the key table and the rounds on keys. Take pins `p` that satisfy `p.Ok` and
`p.Lines κ`, and items `t` from `frontA` for which `Middle` fails. Then, for every table `c` of the oracle `O2`,
`frontB β p l t` is doomed at error κ for the predicate `Checks`, so one of the four checks fails but for an error of at most
κ at each draw. -/
def FrontBStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (p : FrontPins) (l : Decode.InnerStmt) (lr0 m1 s : ℕ) (κ : ℚ) (t : Items K) (a c : Tab K),
    p.Ok → p.Lines κ → ¬ Middle β l p.n lr0 s t a →
    Doomed (ENNReal.ofReal κ) (fun t' => Checks β l p.n lr0 m1 p.t s t' a c) (frontB β p l t)

/-- Soundness of link 1. Assume `4 ≤ n` and 2^13 / |E| ≤ κ. If the digest words of `l` differ from those held in the spare
slots read from the table `a`, then the link that `link1 β l` draws holds with chance at most κ. -/
def LinkOneStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (l : Decode.InnerStmt) (n lr0 : ℕ) (κ : ℚ) (a : Tab K),
    4 ≤ n → (2 ^ 13 : ℚ) / Fintype.card E ≤ κ → ¬ l.Clear (slots β n lr0 a) →
    Doomed (ENNReal.ofReal κ) (fun k : Link E => k.Holds β n lr0 9 a) (link1 β l)

/-- The closed form of link 1's weight, for a basis with `β b = x ^ b`. It claims that the sum over bits b < 64 and words
j < 512 of eq(ps, b) eq(pj, j) times the weight of `linkAt β l u` equals the product over k < 6 of (1 + ps_k (1 +
x^(2^k))), times the product over k < 4 of (1 + u^(2^k) + pj_k), times the sum over blocks bl in 7 to 14 and 20 to 24
of eq(u^(2^(4+k)), bl) eq(pj_(4+k), bl). -/
def LinkWeightStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (x : K) (l : Decode.InnerStmt) (u : E) (ps pj : ℕ → E),
    (∀ b, β b = x ^ (b : ℕ)) →
    ∑ b ∈ range 64, ∑ j ∈ range 512, eqv 6 ps b * eqv 9 pj j * (linkAt β l u).wt b j =
      (∏ k ∈ range 6, (1 + ps k * (1 + algebraMap K E x ^ 2 ^ k))) *
        (∏ k ∈ range 4, (1 + u ^ 2 ^ k + pj k)) *
        ∑ bl ∈ Icc 7 14 ∪ Icc 20 24,
          eqv 5 (fun k => u ^ 2 ^ (4 + k)) bl * eqv 5 (fun k => pj (4 + k)) bl

/-- The slots with no key meet the ring rows of the zero key. For each slot j < 2^n with j < 16 or j ≥ s, and each
coefficient u < 256, the value `yv` of each polynomial k < 6 plus 1 if j < s is zero modulo q. The nibble of tr read
from planes 252 to 255 is also zero modulo q. -/
def Filled (n s : ℕ) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ j < 2 ^ n, j < 16 ∨ s ≤ j → ∀ u < 256,
    (∀ k < 6, yv (blk (T j)) k u + (if j < s then 1 else 0) ≡ 0 [ZMOD 8380417]) ∧
      bits (blk (T j)) 252 4 u ≡ 0 [ZMOD 8380417]

/-- Completeness of the front and of link 1. Assume `p.Ok`, n ≥ 6, n ≤ `m1` ≤ n + 4, a group `g` with `g.logMsg = m1 + 1`,
a bitmap below 2^n with `s` used slots, and 0 ≤ δ below the pass chance of each nonce. If the ring and digest
relations hold and the slots are `Filled`, then `frontA p` is not doomed at δ for `Middle`. For each `t` in `Middle`,
some table `c` on `g` over 14 * 2^(n + 4 - m1) columns leaves `frontB β p l t` not doomed at δ for `Checks`. If the
digest words match the slots, then `link1 β l` is not doomed at δ. -/
def FrontLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] [Field E] [Algebra K E] [Fintype E]
    [CharP E 2] (β : Module.Basis (Fin 64) (ZMod 2) K) (p : FrontPins) (l : Decode.InnerStmt)
    (lr0 m1 s : ℕ) (g : Group) (δ : ℚ) (a : Tab K),
    p.Ok → 6 ≤ p.n → p.n ≤ m1 → m1 ≤ p.n + 4 → g.logMsg = m1 + 1 → l.bm ⊆ range (2 ^ p.n) →
    Count l p.n s → 0 ≤ δ → (∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b) →
    (l.Ring (slots β p.n lr0 a) → l.DigestRows (slots β p.n lr0 a) → Filled p.n s (slots β p.n lr0 a) →
      ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle β l p.n lr0 s t a) (frontA p)) ∧
    (∀ t, Middle β l p.n lr0 s t a → ∃ c, On g (range (14 * 2 ^ (p.n + 4 - m1))) c ∧
      ¬ Doomed (ENNReal.ofReal δ) (fun t' => Checks β l p.n lr0 m1 p.t s t' a c) (frontB β p l t)) ∧
    (l.Clear (slots β p.n lr0 a) →
      ¬ Doomed (ENNReal.ofReal δ) (fun k : Link E => k.Holds β p.n lr0 9 a) (link1 β l))

end Aggregate.Iop.Inner
