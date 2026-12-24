import Aggregate.Inner.Statement.RingCheckBase
import Aggregate.Unregistered.Statement.Inner.Eqs
/-! # The ring check and links 1 and 3 of the inner proof for unregistered keys

This module gives the rounds of the ring check of the inner proof for unregistered keys, in two parts that lie before
and after the sample of the oracle O2. It also defines the rows of the pair table and links 1 and 3 on the slot oracle
O1. The opened rows are computed from the pairs in the statement, so the pair table is an exact codeword here. The
statements cover the soundness of both parts and both links, the closed forms of the two weights, and the controls.
The module follows sections 2, 4 and 5 of specs/unregistered-keys.md, which amend section 5 of specs/aggregate-inner-proof.md. -/
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered (pt wordWeight closedWeight AllHold)
open Aggregate.Circuit.Unregistered.KOk (ownRows blockL)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- Each of the six kinds of round of the ring check has an error of at most `κ`, once multiplied by the chance `pass` of
its nonce. With e_0 = `eps 0` and e_1 = `eps 1`, the errors are max(33 e_0, 27 e_1) for wr and tf, 511 e_1 for r,
max(3 e_0, 2 e_1) for a slot round, max(10 e_0, 10 e_1) for phi, and 2 e_1 for a round after the queries. The queries
to the pair table and mq err with ((64 * 2^n - 1) / 2^22)^t + t e_1. -/
def frontLines (p : FrontPins) (κ : ℚ) : Prop :=
  max (33 * eps 0) (27 * eps 1) * pass p.gW ≤ κ ∧ 511 * eps 1 * pass p.gR ≤ κ ∧
    max (3 * eps 0) (2 * eps 1) * pass p.gSlot ≤ κ ∧ max (10 * eps 0) (10 * eps 1) * pass p.gPhi ≤ κ ∧
    2 * eps 1 * pass p.gRound ≤ κ ∧
    (((64 * 2 ^ p.n - 1) / (8192 * 512)) ^ p.t + p.t * eps 1) * pass p.gReg ≤ κ

section Listing
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]

/-- This lists the clear items of half `π` from wr to phi in the order of the run, without the bits of s. Item 0 is `wR`,
then come the `n` draws `tf`, the 256 values of the quotient `mq`, the draw `r`, four items for each slot round from
bit n - 1 down (three values, then the challenge), the 11 values `v`, and `phi` at item 5 n + 269. Later items are
zero. -/
def packA (n : ℕ) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256) (r : Fin 9 → K)
    (s : Rounds K) (v : Read K 11 11) (phi : Fin 9 → K) : Items K := fun π i =>
  if i = 0 then point wR
  else if i ≤ n then point (point tf (i - 1))
  else if i < n + 257 then mq.items π (i - (n + 1))
  else if i = n + 257 then point r
  else if i < 5 * n + 258 then
    if (i - (n + 258)) % 4 = 3 then s.2 (n - 1 - (i - (n + 258)) / 4)
    else s.1 (n - 1 - (i - (n + 258)) / 4) π ((i - (n + 258)) % 4)
  else if i < 5 * n + 269 then v.items π (i - (5 * n + 258))
  else if i = 5 * n + 269 then point phi else 0

/-- This is the ring check up to the sample of O2. It draws wr and tf, reads 256 quotient values in each half, draws r,
runs `p.n` slot rounds with 3 values for half 0 and 2 for half 1, reads A_0..A_10 in each half and draws phi. A nonce
comes before each of these challenges, one serving wr and tf together, and the output is `packA`. -/
noncomputable def frontA (p : FrontPins) : Prot (Items K) :=
  ground p.gW ((Fin 9 → K) × (Fin p.n → Fin 9 → K)) fun d =>
  send (Read K 256 256) fun mq => ground p.gR (Fin 9 → K) fun r =>
  (roundsTree p.gSlot 3 2 p.n 0).bind fun s =>
  send (Read K 11 11) fun v => ground p.gPhi (Fin 9 → K) fun phi =>
  ret (packA p.n d.1 d.2 mq r s v phi)

end Listing

/-- This is column (`c`, `h`) of the pair table in half `π`, evaluated at `z`. It is the sum over slots i < 2^n and k < 64
of coefficient 64 h + k of row `c` of slot i, times z^(64 i + k). -/
def pairCol (l : KInner) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (c h : ℕ) : ZMod (prime π) :=
  ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (pairRow l π i c (64 * h + k) : ZMod (prime π)) * z ^ (64 * i + k)

/-- This is value `i` of half `π` in the row of the pair table at the point `z`. Values 0 to 127 are the columns (37 + i
div 4, i mod 4), and the next `np n` values are the power columns. All later values are zero, which covers the four
zero values that end half 0. -/
def leafVal (l : KInner) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (i : ℕ) : ZMod (prime π) :=
  if i < 128 then pairCol l n π z (37 + i / 4) (i % 4)
  else if i < 128 + np n then z ^ powExp n (i - 128) else 0

section ListingB
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- This is word `w` of half `π` in the row of the pair table at position `x`. It holds the least residues of values 2 w
and 2 w + 1 at the point `regPoint π x`, as value 2 w plus 2^32 times value 2 w + 1. -/
noncomputable def leafItem (l : KInner) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (w : ℕ) : K :=
  wordOf β ((leafVal l n π (regPoint π x) (2 * w)).val + 2 ^ 32 * (leafVal l n π (regPoint π x) (2 * w + 1)).val)

variable [Fintype K]

/-- This lists the clear items of half `π` up to the end of the ring check, without the bits of s. The items below `itemsA
n` are those of `t₀`, item 5 n + 270 is the draw `mu` (mq in the specification), and the next `nq` items are the rows
of the pair table at the positions `qs`. Then come three items for each of the n + 6 rounds from round n + 5 down (two
values, then the challenge), and the values fs and us of `fu`. -/
noncomputable def packB (l : KInner) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
    (qs : List (ℕ × ℕ)) (s : Rounds K) (fu : Read K 2 2) : Items K := fun π i =>
  if i < itemsA n then t₀ π i
  else if i = 5 * n + 270 then point mu
  else if i < 5 * n + 271 + nq then leafItem β l n π (qs.getD (i - (5 * n + 271)) 0)
  else if i < 8 * n + 289 + nq then
    if (i - (5 * n + 271 + nq)) % 3 = 2 then s.2 (n + 5 - (i - (5 * n + 271 + nq)) / 3)
    else s.1 (n + 5 - (i - (5 * n + 271 + nq)) / 3) π ((i - (5 * n + 271 + nq)) % 3)
  else fu.items π (i - (8 * n + 289 + nq))

/-- This is the ring check after the sample of O2, continued from the items `t₀`. After one nonce it draws the query words
and mq, runs `p.n` + 6 rounds that each read two values a half and draw a challenge after a nonce, and reads fs and us
in each half. The output is `packB`, whose opened rows are computed from the pairs of `l`. -/
noncomputable def frontB (p : FrontPins) (l : KInner) (t₀ : Items K) : Prot (Items K) :=
  ground p.gReg ((Query p.t p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) fun d =>
  (roundsTree p.gRound 2 2 (p.n + 6) 0).bind fun s =>
  send (Read K 2 2) fun fu =>
  ret (packB β l p.n p.t t₀ d.2 (queryList p.t p.capLog d.1) s fu)

end ListingB

section Links
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Link 1 ties the digest words to O1, with the slot point and value of `linkAt β l.view u`. An address `a` counts words
from the start of lane 28, and word x < 512 of the first half of the plane block lies at 4,096 (x div 256) + 3,840 +
(x mod 256). The weight there is that of `linkAt` on word x, and it is zero where a mod 4,096 is below 3,840. -/
noncomputable def link1 (l : KInner) (u : E) : Link E :=
  { linkAt β l.view u with
    wt := fun b a => if 3840 ≤ a % 4096 then (linkAt β l.view u).wt b (256 * (a / 4096) + (a % 4096 - 3840)) else 0 }

/-- Link 3 ties the records and the copies to O1, with `cw` i = u'^(2^i) and `cs` i = u'^(2^(13 + i)). Its slot point is
`cs`, and its weight on bit b of address a is `wordWeight cw a` (om[a] in the specification) times X^b. Its value is
the record table of `rowsOf l` at (`cs`, `cw`), which the specification calls Pv. -/
noncomputable def link3 (X : E) (l : KInner) (n : ℕ) (u' : E) : Link E :=
  let cw : ℕ → E := fun i => u' ^ 2 ^ i
  let cs : ℕ → E := fun i => u' ^ 2 ^ (13 + i)
  ⟨cs, fun b a => wordWeight cw a * X ^ b, pt X n (rowsOf l) cs cw⟩

end Links

/-- This states the soundness of `frontA`. The parameters satisfy `p.Ok` and `frontLines p κ`, and `l.s` is at most 2^n.
The slots read from the table `a` of O1 break `RingRows`, the ring equations of the entries' slots, or `Digest`, the
equations of the digest. Then `frontA p` is `Doomed` at error `κ` for the goal `Middle`, which asks for check 1 and
the claim batched by phi in both halves. -/
def FrontAStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (p : FrontPins) (l : KInner) (lr0 : ℕ) (κ : ℚ) (a : Tab K),
    p.Ok → frontLines p κ → l.s ≤ 2 ^ p.n →
    ¬ (RingRows l (slots β p.n lr0 a) ∧ Digest l (slots β p.n lr0 a)) →
    Doomed (ENNReal.ofReal κ) (fun t => Middle β l p.n lr0 t a) (frontA p)

/-- This states the soundness of `frontB`. The parameters satisfy `p.Ok` and `frontLines p κ`, `l.s` is at most 2^n, and
the items `t` fail `Middle` for the table `a` of O1. Then, for every table `c` of O2, `frontB β p l t` is `Doomed` at
error `κ` for the goal `Checks`, the checks of the ring check on the final items. -/
def FrontBStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (p : FrontPins) (l : KInner) (lr0 m1 : ℕ) (κ : ℚ) (t : Items K) (a c : Tab K),
    p.Ok → frontLines p κ → l.s ≤ 2 ^ p.n → ¬ Middle β l p.n lr0 t a →
    Doomed (ENNReal.ofReal κ) (fun t' => Checks β p.n lr0 m1 p.t l.s t' a c) (frontB β p l t)

/-- This states the soundness and completeness of links 1 and 3, for n at least 4, a finite field `E` of characteristic 2
and the basis `β` of powers of `x`. If the slots of `a` fail `Clear`, which ties them to the digest words, link 1
holds for a uniform u with chance at most 2^13 / |E|. If they fail `AllHold`, which ties them to the records and the
copies to their sources, link 3 holds with chance at most 2^(13 + n) / |E|. If `Clear` holds, link 1 holds at every u.
If `AllHold` holds, link 3 holds at every u. -/
def LinksStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (x : K) (l : KInner) (n lr0 : ℕ) (a : Tab K),
    4 ≤ n → (∀ b, β b = x ^ (b : ℕ)) →
    let one := fun u : E => LinkAt β n lr0 1 (link1 β l u) a
    let three := fun u : E => LinkAt β n lr0 3 (link3 (algebraMap K E x) l n u) a
    (¬ Clear l (slots β n lr0 a) → chance {u | one u} ≤ 2 ^ 13 / Fintype.card E) ∧
    (¬ AllHold n (rowsOf l) (slots β n lr0 a) → chance {u | three u} ≤ 2 ^ (13 + n) / Fintype.card E) ∧
    (Clear l (slots β n lr0 a) → ∀ u, one u) ∧ (AllHold n (rowsOf l) (slots β n lr0 a) → ∀ u, three u)

/-- This gives closed forms for the extensions of the weights of links 1 and 3 at a bit point `ps` of 6 coordinates and a
word point `pj` of 13, when `β` is the basis of powers of `x` and `E` has characteristic 2. Put `word` = the product
over k < 6 of 1 + ps_k (1 + x^(2^k)). For link 1 the extension is pj_8 pj_9 pj_10 pj_11 times `word`, times the
product over k < 4 of 1 + u^(2^k) + pj_k, times the sum over blocks 7 to 14 and 20 to 24 of eq((u^16, ..., u^256),
block) eq((pj_4, ..., pj_7, pj_12), block). For link 3 it is `word` times the sum over a < 2^13 of eq(pj, a) om[a],
where om[a] is `wordWeight` at the point (u, u^2, u^4, ...). It also equals `closedWeight` at that point. -/
def LinkWeightStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (x : K) (l : KInner) (n : ℕ) (u : E) (ps pj : ℕ → E),
    (∀ b, β b = x ^ (b : ℕ)) →
    let ext := fun k : Link E => ∑ b ∈ range 64, ∑ j ∈ range (2 ^ 13), eqv 6 ps b * eqv 13 pj j * k.wt b j
    let word := ∏ k ∈ range 6, (1 + ps k * (1 + algebraMap K E x ^ 2 ^ k))
    ext (link1 β l u) = (∏ i ∈ Ico 8 12, pj i) * (word * (∏ k ∈ range 4, (1 + u ^ 2 ^ k + pj k)) *
      ∑ bl ∈ Icc 7 14 ∪ Icc 20 24, eqv 5 (fun k => u ^ 2 ^ (4 + k)) bl *
        eqv 5 (fun k => if k < 4 then pj (4 + k) else pj 12) bl) ∧
    ext (link3 (algebraMap K E x) l n u) =
      word * ∑ a ∈ range (2 ^ 13), eqv 13 pj a * wordWeight (fun i => u ^ 2 ^ i) a ∧
    ext (link3 (algebraMap K E x) l n u) = closedWeight (algebraMap K E x) (fun i => u ^ 2 ^ i) ps pj

/-- The slots with no entry meet their ring equations modulo q = 8,380,417, for each polynomial k < 6 and coefficient u <
256. In a spare slot j < 16, the value k' + 32 (v' + x) given by `Decode.yv` is -1, which means w = 0. In a slot j
from `s` to 2^n - 1, that value equals 32 times coefficient u of the sum of the slot's own rows 5 k + m times Z(m),
for m < 5, plus row 30 + k times pos + (q - 1) neg, with no offset on Z or on the value. -/
def Filled (n s : ℕ) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ k < 6, ∀ u < 256, (∀ j < 16, yv (blockL (T j)) k u + 1 ≡ 0 [ZMOD 8380417]) ∧
    ∀ j ∈ Ico s (2 ^ n), 32 * (∑ m ∈ range 5, mulX 256 (ownRows (T j) (5 * k + m)) (Z (blockL (T j)) m) u +
      mulX 256 (ownRows (T j) (30 + k))
        (fun i => plane (blockL (T j)) 250 i + (8380417 - 1) * plane (blockL (T j)) 251 i) u) ≡
      yv (blockL (T j)) k u [ZMOD 8380417]

/-- This is the control for `FrontAStmt` and `FrontBStmt`: on true data neither part is doomed. The hypotheses are `p.Ok`,
6 ≤ n ≤ `m1`, `g.logMsg` = `m1` + 1, `l.s` ≤ 2^n, and a `δ` ≥ 0 below the chance `pass` of each of the six nonces. If
the slots of `a` meet `RingRows`, `Digest` and `Filled`, then `frontA p` is not `Doomed` at `δ` for `Middle`. For any
items `t` that meet `Middle`, there is a table `c` of O2 on the first ceil(216 / 2^(m1 - n)) columns of `g` such that
`frontB β p l t` is not `Doomed` at `δ` for `Checks`. -/
def FrontLiveStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K) (p : FrontPins)
    (l : KInner) (lr0 m1 : ℕ) (g : Group) (δ : ℚ) (a : Tab K),
    p.Ok → 6 ≤ p.n → p.n ≤ m1 → g.logMsg = m1 + 1 → l.s ≤ 2 ^ p.n →
    0 ≤ δ → (∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b) →
    (RingRows l (slots β p.n lr0 a) → Digest l (slots β p.n lr0 a) → Filled p.n l.s (slots β p.n lr0 a) →
      ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle β l p.n lr0 t a) (frontA p)) ∧
    ∀ t, Middle β l p.n lr0 t a → ∃ c, On g (range ((216 + 2 ^ (m1 - p.n) - 1) / 2 ^ (m1 - p.n))) c ∧
      ¬ Doomed (ENNReal.ofReal δ) (fun t' => Checks β p.n lr0 m1 p.t l.s t' a c) (frontB β p l t)

end Aggregate.Iop.Inner.Any
