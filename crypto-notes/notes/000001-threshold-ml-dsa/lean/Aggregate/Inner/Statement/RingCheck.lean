import Aggregate.Inner.Statement.Errors
import Aggregate.Inner.Statement.Relation
import Aggregate.Inner.Statement.RingCheckBase
/-! # The inner proof's front and link 1 over a general digest shape

This module restates the parts of the inner proof's front that read the digest, for a digest of any `Shape`. It
defines the conditions on a table of slots (ring rows, digest rows, digest words), the weights and the numerator of
the quotient of the ring check, check 1 and the batch of section 5 of specs/aggregate-inner-proof.md, and link 1 of
its section 7. It then states the soundness of the round of `wR`, the round-by-round soundness of the front up to
`phi` and of link 1, and the error lines of section 11 at the pinned shape. As controls, it states that a table which
meets the conditions is not `Doomed` in the front or in link 1. -/
open Aggregate.Iop.Decode

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open scoped Classical

namespace Aggregate.Iop.Mod

variable (s : Shape)

/-- The shape has at least one column, so `0 < s.w`. Its spare slots hold all digest entries at two a slot, so `s.E ≤ 2 *
s.s0`. -/
def Shape.Fits : Prop := 0 < s.w ∧ s.E ≤ 2 * s.s0

/-- `Ring` holds if, for each set offset, the plane block of its slot meets the ring rows under that offset's key rows of
half 0. `DigestRows` holds if, in both halves and for each entry `ρ < s.E` and each coefficient, the sum over set
offsets of matrix rows times digits equals the value that spare slot `ρ / 2` holds, modulo the half's prime. `Clear`
holds if, for each `ρ < 2 * s.s0`, spare slot `ρ / 2` shows the digest words of entry `ρ` when `ρ < s.E`, and zero
words otherwise. -/
def Ring (l : InnerStmt) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ i ∈ l.bm, RingRows (l.R 0 i) (blk (T (l.slot s i)))
@[inherit_doc Ring]
def DigestRows (l : InnerStmt) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ π < 2, ∀ ρ < s.E, ∀ u < 256,
    ∑ j ∈ l.bm, s.dot (fun t c => l.R π j (37 + s.w * t + c)) (digit (blk (T (l.slot s j))))
      (s.group ρ) (s.row ρ) u ≡ held (blk (T (ρ / 2))) ρ u [ZMOD qHalf π]
@[inherit_doc Ring]
def Clear (l : InnerStmt) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ ρ < 2 * s.s0, Shows (blk (T (ρ / 2))) (if ρ < s.E then l.words else 0) ρ

/-- The absorbed count `m` equals `s.s0` plus the weight of the bitmap, and it is at most the number 2^n of slots. -/
def Count (l : InnerStmt) (n m : ℕ) : Prop := m = s.s0 + #l.bm ∧ m ≤ 2 ^ n

/-- `indexRow` gives coefficient `u` of row `c` of the key at offset `i` in half `π`. Rows below 37 are zero in half 1. -/
def indexRow (l : InnerStmt) (π : Fin 2) (i c u : ℕ) : ℤ := if π = 1 ∧ c < 37 then 0 else l.R π i c u

/-- `slotRow` gives coefficient `u` of key row `c` of slot `j` in half `π`. It sums `indexRow` over the set offsets whose
slot is `j`, so it is zero if no set offset has that slot. Through `indexRow`, rows below 37 are zero in half 1. -/
def slotRow (l : InnerStmt) (π : Fin 2) (j c u : ℕ) : ℤ :=
  ∑ i ∈ l.bm, if l.slot s i = j then indexRow l π i c u else 0

section Ring
variable {F : Type} [CommRing F]

/-- The weight o(γ, t): wR^(7 + ρ) for the element `ρ` that row `t` names in group `γ`, or zero if it names none. Rows `t
< s.k` name element `s.k * γ + t`, and row `s.k + cl` names element `s.g * s.k + γ + s.g * cl` when `γ + s.g * cl <
11`. -/
def weight (wR : F) (γ t : ℕ) : F :=
  if t < s.k then wR ^ (7 + (s.k * γ + t))
  else if γ + s.g * (t - s.k) < 11 then wR ^ (7 + (s.g * s.k + (γ + s.g * (t - s.k)))) else 0

/-- The value at `r` of the polynomial whose 256 integer coefficients are given by `f`. -/
def valueAt (r : F) (f : ℕ → ℤ) : F := ∑ u ∈ range 256, (f u : F) * r ^ u

/-- The value g_j at `r` for a slot with plane block `L` and key rows `R`, as in section 5 of specs/aggregate-inner-proof.md. For each k < 6 it adds `wR ^ k`
times the sum of R[5 k + m] (Z_m - 524091 `σ`) over m < 5, plus R[30 +
k] times pos + (q - 1) neg, less (`yv` + `σ`) times `i32`; it then adds `wR ^ 6` times R[36] less the nibbles of tr.
The flag `σ` is 1 for slots below the count and 0 from it on, so for a live slot (`yv` + 1) `i32` is w_k. -/
def ringAt (i32 wR r : F) (L : ℕ → BitVec 64) (R : ℕ → ℕ → ℤ) (σ : ℤ) : F :=
  ∑ k ∈ range 6, wR ^ k *
    (∑ m ∈ range 5, valueAt r (R (5 * k + m)) * valueAt r (fun u => Z L m u - 524091 * σ) +
      valueAt r (R (30 + k)) *
        valueAt r (fun u => plane L 250 u + (8380417 - 1) * plane L 251 u) -
      valueAt r (fun u => yv L k u + σ) * i32) +
    wR ^ 6 * (valueAt r (R 36) - valueAt r (bits L 252 4))

/-- The value A_i at `r` for key rows `R` and digit i = γ + g c. It sums over the rows t < k + w the weight o(γ, t) times
row 37 + w t + c at `r`, with γ = i mod g and c = i div g. -/
def factorAt (wR r : F) (R : ℕ → ℕ → ℤ) (i : ℕ) : F :=
  ∑ t ∈ range (s.k + s.w), weight s wR (i % s.g) t * valueAt r (R (37 + s.w * t + i / s.g))

/-- The numerator at `r` of the honest quotient in the ring check of section 5 of specs/aggregate-inner-proof.md. It is
`on` times the sum over slots j < 2^n of eq(tf, j) g_j, with `σ` = 1 exactly for j < `m`, plus the sum over slots and
digits i < 11 of A_i times digit i, less the sum over entries ρ < E of `wR` ^ (7 + ρ) times entry ρ as held in spare
slot ρ / 2. -/
def numerator (n m : ℕ) (on i32 wR : F) (tf : ℕ → F) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ)
    (r : F) : F :=
  on * ∑ j ∈ range (2 ^ n), eqZ n tf j *
      ringAt i32 wR r (blk (T j)) (Rs j) (if j < m then 1 else 0) +
    ∑ j ∈ range (2 ^ n), ∑ i ∈ range 11,
      factorAt s wR r (Rs j) i * valueAt r (digit (blk (T j)) i) -
    ∑ ρ ∈ range s.E, wR ^ (7 + ρ) * valueAt r (held (blk (T (ρ / 2))) ρ)

variable (V : ValsA F) (n : ℕ)

/-- `sw1` sums o_(2x) e[x][0] and `sw2` sums o_(2x+1) e[x][0], each over the spare slots `x` that hold such an element of
the digest. -/
def sw1 : F := ∑ x ∈ range ((s.E + 1) / 2), V.o (2 * x) * V.e n x 0
@[inherit_doc sw1]
def sw2 : F := ∑ x ∈ range (s.E / 2), V.o (2 * x + 1) * V.e n x 0

/-- `sl` is the list (sw1, 64 sw1, RX sw1, 64 sw2, RX sw2), and `sh` is sw2 at 0 and 1024 `sl` elsewhere. `ws` gives the
weight of each link segment as in section 5's table, using these sums and keeping the values of `ValsA` for segments 5
to 13. `Check1` states that the slot rounds, started from (r^256 + 1) quot(r), end at the sum of the weighted link
rows plus the term in `et`. -/
def sl (i : ℕ) : F :=
  [sw1 s V n, 64 * sw1 s V n, (RX : F) * sw1 s V n, 64 * sw2 s V n,
    (RX : F) * sw2 s V n].getD i 0
@[inherit_doc sl]
def sh (i : ℕ) : F := if i = 0 then sw2 s V n else 1024 * sl s V n i
@[inherit_doc sl]
def ws (on i32 : F) (m : ℕ) : F :=
  if m < 5 then V.et n on * V.v (11 + m) + V.v m - sl s V n m
  else if m < 14 then V.ws n on i32 m
  else 1024 * V.et n on * V.v (11 + (m - 14)) + V.v (5 + (m - 14)) - sh s V n (m - 14)
@[inherit_doc sl]
def Check1 (m : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) : Prop :=
  rounds V.slotStep n ((V.r ^ 256 + 1) * ∑ u ∈ range 256, V.mq u * V.r ^ u) =
    ∑ l ∈ range 64, V.r ^ l * ∑ x ∈ range 19, ws s V n on i32 x * V.ls n T x l +
      V.et n on * (V.wR ^ 6 * V.v 17 - (∑ j ∈ range m, eqZ n V.xs j) * (∑ u ∈ range 256, V.r ^ u) *
        (524091 * ∑ p ∈ range 5, V.v (11 + p) + ∑ k ∈ range 6, V.wR ^ k * i32))

/-- The weight of row `x` of a key in the batch. Rows below 37 keep the weights of `ValsA`. Row 37 + w t + c gets the sum
over groups `γ` of phi^i o(γ, t), for the digits i = γ + g c below 11. -/
def wc (x : ℕ) : F :=
  if x < 37 then V.wc x else ∑ γ ∈ range s.g, let i := γ + s.g * ((x - 37) % s.w)
    if i < 11 then V.phi ^ i * weight s V.wR γ ((x - 37) / s.w) else 0

/-- `ehat` is the value eh[key] of check 3 in section 5 of specs/aggregate-inner-proof.md. It is eq(xs, j) if offset
`key` is set in the bitmap and j is its slot. It is zero if the offset is not set. -/
noncomputable def ehat (l : InnerStmt) (key : ℕ) : F :=
  if key ∈ l.bm then eqZ n V.xs (l.slot s key) else 0

end Ring

section Words
variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The state after `phi` in the front. In both halves, check 1 holds on the slots of table `a`, and the batch equals the
sum over keys of `ehat` times the weighted values at `r` of the key's 37 + (k + w) w rows. -/
def Middle (l : InnerStmt) (n lr0 m : ℕ) (t : Items K) (a : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    Check1 s V n m (onF π) (inv32 π) (slots β n lr0 a) ∧
      V.batch = ∑ key ∈ range (2 ^ n), ehat s V n l key *
        ∑ x ∈ range (37 + (s.k + s.w) * s.w), wc s V x * valueAt V.r (indexRow l π key x)

/-- Word `y` of a plane block is a digest word: its block `y / 16` lies in 9 to 14 or in 19 to 24. -/
def IsClear (y : ℕ) : Prop := y / 16 ∈ Icc 9 14 ∪ Icc 19 24

/-- The digest word clear_x[y] at word `y` of spare slot `x`. Blocks below 19 carry element 2x and later blocks element 2x
+ 1. The word is the matching digest word of that element if the element exists, and zero otherwise. -/
def clearWord (l : InnerStmt) (x y : ℕ) : BitVec 64 :=
  let ρ := 2 * x + if y / 16 < 19 then 0 else 1
  if ρ < s.E then l.words (96 * ρ + (y - start ρ)) else 0

/-- Link 1 at the challenge `u`, with word point cw_k = u^(2^k) over 9 coordinates and slot point cs_k = u^(2^(9 + k)) for
`k < c`, filled with zeros. Its weight on bit `b` of a digest word `y` is eq(cw, y) times basis element `b`, and zero
elsewhere. Its value sums eq(cs, x) eq(cw, y) clear_x[y] over spare slots and digest words. -/
noncomputable def linkAt (c : ℕ) (l : InnerStmt) (u : E) : Link E :=
  let cw : ℕ → E := fun k => u ^ 2 ^ k
  let cs : ℕ → E := fun k => u ^ 2 ^ (9 + k)
  { pl := fun k => if k < c then cs k else 0
    wt := fun b y => if h : b < 64 ∧ IsClear y then eqv 9 cw y * algebraMap K E (β ⟨b, h.1⟩) else 0
    val := ∑ x ∈ range (2 ^ c), eqv c cs x * ∑ y ∈ range 512, eqv 9 cw y *
      if IsClear y then algebraMap K E (wordOf β (clearWord s l x y).toNat) else 0 }

@[inherit_doc linkAt]
noncomputable def link1 [Fintype E] (c : ℕ) (l : InnerStmt) : Prot (Link E) :=
  draw E fun u => ret (linkAt s β c l u)

end Words

/-- The tests on the front's parameters `p`. The slot bits `n` are even and at most the entry count `E`, the cap's
logarithm is at most 13, the query count `t` is below 2^(capLog + 1), and each grinding width of the front is at most
56. -/
def PinsOk (p : FrontPins) : Prop :=
  Even p.n ∧ p.n ≤ s.E ∧ p.capLog ≤ 13 ∧ p.t < 2 ^ (p.capLog + 1) ∧
    ∀ g ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], g ≤ 56

/-- The error charged to the draw of `wR` and `tf` before its nonce: the larger of (E + 6) e_0 and E e_1. At the pinned
shape this is max(113 e_0, 107 e_1). -/
def chargeW : ℚ := max ((s.E + 6) * eps 0) (s.E * eps 1)

/-- Each round of the front meets the bound `κ` once its nonce is paid: the charge of the round times the pass chance of
its grinding width is at most `κ`. The rounds are `wR` with `chargeW`, `r` with 511 e_1, a slot round with max(3 e_0,
2 e_1), `phi` with 17 e_0, a round on keys with 2 e_1, and the queries to the key table with ((64 2^n - 1) / 2^22)^t +
t e_1. -/
def Lines (p : FrontPins) (κ : ℚ) : Prop :=
  chargeW s * pass p.gW ≤ κ ∧ 511 * eps 1 * pass p.gR ≤ κ ∧
    max (3 * eps 0) (2 * eps 1) * pass p.gSlot ≤ κ ∧ 17 * eps 0 * pass p.gPhi ≤ κ ∧
    2 * eps 1 * pass p.gRound ≤ κ ∧
    (((64 * 2 ^ p.n - 1) / (8192 * 512)) ^ p.t + p.t * eps 1) * pass p.gReg ≤ κ

/-- The front's parameters of a size class, taken from its pins `P`, with `gW` bits of grinding before the draw of `wR`. -/
def pinsOf (P : Pins) (gW : ℕ) : FrontPins :=
  ⟨P.n, P.t, P.capLog, gW, P.gR, P.gSlot, P.gPhi, P.gReg, P.gRound⟩

/-- `Filled` constrains each slot `j` below 2^n that is spare (`j < s.s0`) or at or past the count (`m ≤ j`). For each
coefficient and each k < 6, `Decode.yv` plus the indicator of `j < m` is zero modulo q. The value on planes 252 to
255, the nibble of tr, is also zero modulo q. -/
def Filled (n m : ℕ) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ j < 2 ^ n, j < s.s0 ∨ m ≤ j → ∀ u < 256,
    (∀ k < 6, yv (blk (T j)) k u + (if j < m then 1 else 0) ≡ 0 [ZMOD 8380417]) ∧
      bits (blk (T j)) 252 4 u ≡ 0 [ZMOD 8380417]

/-- For every shape that fits, a table that satisfies `Good` satisfies `Ring` and `DigestRows`. Conversely, suppose the
slot of each set offset passes the slot circuit for that offset's message, and `Ring`, `DigestRows` and `Clear` hold.
Then `Good` holds. -/
def PartsStmt : Prop :=
  ∀ s l T, s.Fits → (Good s l T → Ring s l T ∧ DigestRows s l T) ∧
    ((∀ i ∈ l.bm, (Circ.Slot.slotCirc (l.msg i)).check (T (l.slot s i))) →
      Ring s l T → DigestRows s l T → Clear s l T → Good s l T)

/-- Let the shape fit, let `n ≤ s.E`, let `Count` hold, and let the table break `Ring` or `DigestRows`. Draw `wR` and
`tf`, the latter from slot bit n - 1 down. Consider the event that each half has a polynomial `mq` of 256 coefficients
such that `numerator`, on the key rows `slotRow`, equals (r^256 + 1) mq(r) at every `r`. This event has chance at most
`chargeW`. -/
def RoundStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (s : Shape) (l : InnerStmt) (n m : ℕ) (T : ℕ → ℕ → BitVec 64),
    s.Fits → n ≤ s.E → Count s l n m → ¬ (Ring s l T ∧ DigestRows s l T) →
    Compressed.chance {d : (Fin 9 → K) × (Fin n → Fin 9 → K) | ∀ π, ∃ mq : ℕ → F π, ∀ r,
      numerator s n m (onF π) (inv32 π) (chalF β π (point d.1))
        (fun k => chalF β π (point (point d.2 (n - 1 - k)))) T (slotRow s l π) r =
      (r ^ 256 + 1) * ∑ u ∈ range 256, mq u * r ^ u} ≤ chargeW s

/-- Let the shape fit, the parameters pass `PinsOk` and `Lines` at `κ`, the bitmap lie below 2^n and `Count` hold. Suppose
the slots of the table `a` break `Ring` or `DigestRows`. Then the front up to `phi` is `Doomed` at `κ` for the goal
`Middle`, which asks check 1 and the batch in both halves. So the bound `κ` holds round by round, for the error of
each round of the front. -/
def FrontAStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (s : Shape) (p : FrontPins) (l : InnerStmt) (lr0 m : ℕ) (κ : ℚ) (a : Tab K),
    s.Fits → PinsOk s p → Lines s p κ → l.bm ⊆ range (2 ^ p.n) → Count s l p.n m →
    ¬ (Ring s l (slots β p.n lr0 a) ∧ DigestRows s l (slots β p.n lr0 a)) →
    Doomed (ENNReal.ofReal κ) (fun t => Middle s β l p.n lr0 m t a) (frontA p)

/-- At the pinned shape, the shape fits, `chargeW` equals max(113 e_0, 107 e_1), there are 2^6 spare slots, and 2^15 /
2^256 is at most 2^-218. For each of the three size classes, with 18 grinding bits before `wR`, the parameters pass
`PinsOk` and every round meets 2^-218. With 17 bits before `wR`, some round misses 2^-218. -/
def LinesStmt : Prop :=
  pinned.Fits ∧ chargeW pinned = max (113 * eps 0) (107 * eps 1) ∧ pinned.s0 = 2 ^ 6 ∧
    (2 ^ (9 + 6) : ℚ) / 2 ^ 256 ≤ 1 / 2 ^ 218 ∧ ∀ P ∈ [pins8, pins10, pins12],
      PinsOk pinned (pinsOf P 18) ∧ Lines pinned (pinsOf P 18) (1 / 2 ^ 218) ∧
        ¬ Lines pinned (pinsOf P 17) (1 / 2 ^ 218)

/-- Let there be 2^c spare slots with c ≤ n, and let 2^(9 + c) divided by the size of the field `E` be at most `κ`.
Suppose `Clear` fails on the table's slots, so some spare slot shows a word other than the statement's digest word, or
a nonzero word where no element lies. Then link 1 yields a claim that holds with chance at most `κ`. -/
def LinkOneStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (s : Shape) (c : ℕ) (l : InnerStmt) (n lr0 : ℕ) (κ : ℚ)
    (a : Tab K), s.s0 = 2 ^ c → c ≤ n → (2 ^ (9 + c) : ℚ) / Fintype.card E ≤ κ →
    ¬ Clear s l (slots β n lr0 a) →
    Doomed (ENNReal.ofReal κ) (fun k : Link E => k.Holds β n lr0 9 a) (link1 s β c l)

/-- Let the basis send bit b to x^b. Then link 1's weight, summed against eq(ps, b) eq(pj, j) over bits b < 64 and words j
< 512, has a closed form. It is the product over k < 6 of 1 + ps_k (1 + x^(2^k)), times the product over k < 4 of 1 +
u^(2^k) + pj_k, times the sum over the digest blocks 9 to 14 and 19 to 24 of eq(u^(2^(4 + k)), bl) eq(pj[4..], bl). -/
def LinkWeightStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (x : K) (s : Shape) (c : ℕ) (l : InnerStmt) (u : E)
    (ps pj : ℕ → E), (∀ b, β b = x ^ (b : ℕ)) →
    ∑ b ∈ range 64, ∑ j ∈ range 512, eqv 6 ps b * eqv 9 pj j * (linkAt s β c l u).wt b j =
      (∏ k ∈ range 6, (1 + ps k * (1 + algebraMap K E x ^ 2 ^ k))) *
        (∏ k ∈ range 4, (1 + u ^ 2 ^ k + pj k)) *
        ∑ bl ∈ Icc 9 14 ∪ Icc 19 24,
          eqv 5 (fun k => u ^ 2 ^ (4 + k)) bl * eqv 5 (fun k => pj (4 + k)) bl

/-- These controls show that the soundness statements are not vacuous. Let `δ` be at least 0. Suppose the shape fits, `p`
passes `PinsOk`, the bitmap lies below 2^n, `Count` holds, nonces of `gW`, `gR`, `gSlot` and `gPhi` bits each pass
with chance above `δ`, and the slots satisfy `Ring`, `DigestRows` and `Filled`. Then the front up to `phi` is not
`Doomed` at `δ` for `Middle`. Separately, if there are 2^c spare slots with c ≤ n, `δ` < 1 and `Clear` holds, then
link 1 is not `Doomed` at `δ` for its claim. -/
def FrontLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] [Field E] [Algebra K E] [Fintype E]
    [CharP E 2] (β : Module.Basis (Fin 64) (ZMod 2) K) (s : Shape) (p : FrontPins) (l : InnerStmt)
    (lr0 m c : ℕ) (δ : ℚ) (a : Tab K), 0 ≤ δ →
    (s.Fits → PinsOk s p → l.bm ⊆ range (2 ^ p.n) → Count s l p.n m →
      (∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi], δ < pass b) → Ring s l (slots β p.n lr0 a) →
      DigestRows s l (slots β p.n lr0 a) → Filled s p.n m (slots β p.n lr0 a) →
      ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle s β l p.n lr0 m t a) (frontA p)) ∧
    (s.s0 = 2 ^ c → c ≤ p.n → δ < 1 → Clear s l (slots β p.n lr0 a) →
      ¬ Doomed (ENNReal.ofReal δ) (fun k : Link E => k.Holds β p.n lr0 9 a) (link1 s β c l))

end Aggregate.Iop.Mod
