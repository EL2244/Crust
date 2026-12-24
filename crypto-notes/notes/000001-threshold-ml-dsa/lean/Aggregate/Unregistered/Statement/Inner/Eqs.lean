import Aggregate.Inner.Statement.Equations
import Aggregate.Unregistered.Statement.Inner.LinkDefs
import Aggregate.Unregistered.Statement.Key.Link
import Aggregate.Unregistered.Statement.KeyTable.Ok
/-! # The ring check of the inner proof for unregistered keys

This module reads the clear items of the inner verifier as field values, in each of the two halves. It states the four
checks of the ring check (section 5 of specs/aggregate-inner-proof.md) with the changes of section 5 of specs/unregistered-keys.md. It also defines conditions
on the words of the slots: the ring equations of each
signature, the equations of the ring digest, and the tie of the spare slots to the digest words. The number `n` is the
specification's nu, and the items are numbered from 0 without the n + 1 bits of s. -/
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode

open Finset
open Aggregate.Circuit.Unregistered (sigWord aCoef t1Coef rowOf AllHold)
open Aggregate.Circuit.Unregistered.KOk (SixRows ownRows blockL)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- The number of clear items from wr to phi. They are wr, the `n` coordinates of tf, the 256 coefficients of quot, r,
four items for each of the `n` slot rounds, the 11 values A_0 to A_10, and phi. -/
def itemsA (n : ℕ) : ℕ := 5 * n + 270

/-- The number of clear items of a half for `t` queries, without the n + 1 bits of s. It is the count 9 nu + 292 + t of
section 5 of specs/unregistered-keys.md, less nu + 1. -/
def nItems (n t : ℕ) : ℕ := 8 * n + 291 + t

/-- The number of words of item `i`, for `t` queries. A drawn challenge has nine words and a read value has five. An
opened row of the pair table has (132 + np) / 2 words, the length of half 0's part, where np is `np n`. -/
def itemLen (n t i : ℕ) : ℕ :=
  if i ≤ n ∨ i = n + 257 ∨ i = 5 * n + 269 ∨ i = 5 * n + 270 then 9
  else if i < n + 257 then 5
  else if i < 5 * n + 258 then (if (i - (n + 258)) % 4 = 3 then 9 else 5)
  else if i < 5 * n + 269 then 5
  else if i < 5 * n + 271 + t then (132 + np n) / 2
  else if i < 8 * n + 289 + t ∧ (i - (5 * n + 271 + t)) % 3 = 2 then 9 else 5

section Parse
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The values in half `π` of the items from wr to phi. The fields hold wr (`wR`), tf, the coefficients of quot (`mq`), r,
the three values d0, d2, d3 of each slot round (`d`), its challenge (`xs`), A_0 to A_10 (`v`) and phi. The items for
slot bits come highest bit first, and an index out of range gives zero. -/
noncomputable def valsA (n : ℕ) (π : Fin 2) (t : Items K) : ValsA (F π) where
  wR := chalF β π (t π 0)
  tf k := if k < n then chalF β π (t π (n - k)) else 0
  mq u := if u < 256 then readF β π (t π (n + 1 + u)) else 0
  r := chalF β π (t π (n + 257))
  d k j := if k < n ∧ j < 3 then readF β π (t π (n + 258 + 4 * (n - 1 - k) + j)) else 0
  xs k := if k < n then chalF β π (t π (n + 258 + 4 * (n - 1 - k) + 3)) else 0
  v i := if i < 11 then readF β π (t π (5 * n + 258 + i)) else 0
  phi := chalF β π (t π (5 * n + 269))

/-- The values in half `π` of the items after phi, for `nq` queries: mq (`mu`), value `i` of the opened row of query `q`
(`leaf`, the limb of half-word i mod 2 of word i div 2), m0 and m2 (`m`) and the challenge (`y`) of each of the n + 6
rounds, fs (`f`) and us (`u`). The rounds come by falling index, so the upper six indices belong to the bits of l and
those below `n` to the key bits. The fields give zero for a query index from `nq` on, for a round index from n + 6 on,
and for a second index of `m` from 2 on. -/
noncomputable def valsB (n nq : ℕ) (π : Fin 2) (t : Items K) : ValsB (F π) where
  mu := chalF β π (t π (5 * n + 270))
  leaf q i := if q < nq then (limb β (t π (5 * n + 271 + q) (i / 2)) (i % 2) : F π) else 0
  m k j := if k < n + 6 ∧ j < 2 then readF β π (t π (5 * n + 271 + nq + 3 * (n + 5 - k) + j)) else 0
  y k := if k < n + 6 then chalF β π (t π (5 * n + 271 + nq + 3 * (n + 5 - k) + 2)) else 0
  f := readF β π (t π (8 * n + 289 + nq))
  u := readF β π (t π (8 * n + 290 + nq))

/-- Coordinate `v` of f[key][l] in half `π`, as an integer below 2^23. Its bit b is the bit that `c2Bit` reads at pi = 24
v + b from the table `c` of the oracle O2, in the layout of section 5 of specs/unregistered-keys.md. -/
noncomputable def fInt (n m1 : ℕ) (c : Tab K) (π : Fin 2) (v key l : ℕ) : ℕ :=
  ∑ b ∈ range 23, if c2Bit β n m1 c π key l (24 * v + b) then 2 ^ b else 0

end Parse

/-- The words of the signature circuit in each slot. Word i of slot `j` is the word of `T j` at the address `sigWord i`. -/
def sigOf (T : ℕ → ℕ → BitVec 64) : ℕ → ℕ → BitVec 64 := fun j => T j ∘ sigWord

section Ring
variable {F : Type} [CommRing F] (V : ValsA F) (B : ValsB F) (n nq s : ℕ) (on i32 : F)

/-- The weight ea[x] for x = 8 j + k with k < 8. It is wr^k e[j][0] if j >= 16 and k < 6, and zero otherwise. -/
def ea (x : ℕ) : F := if 16 ≤ x / 8 ∧ x % 8 < 6 then V.wR ^ (x % 8) * V.e n (x / 8) 0 else 0

/-- The link value LA[p][u]: `on` times the sum over slots j < 2^n and k < 6 of ea[8 j + k] times a coefficient read from
the words `T j`. The coefficient is `aCoef (T j) k p u`, coefficient `u` of entry (k, p) of the matrix A in the
transform domain, for p < 5, and `t1Coef (T j) k u`, coefficient `u` of t1[k], otherwise. The checks take `on` as 1 in
half 0 and 0 in half 1. -/
def la (T : ℕ → ℕ → BitVec 64) (p u : ℕ) : F :=
  on * ∑ j ∈ range (2 ^ n), ∑ k ∈ range 6,
    ea V n (8 * j + k) * ((if p < 5 then aCoef (T j) k p u else t1Coef (T j) k u : ℕ) : F)

/-- The interpolation weight Lg_u = on 256^-1 prod_(i<8) (1 + (r / zt_u)^(2^i)), where zt_u is `Circuit.Ring.zetaAt u`.
The two inverses are taken modulo q, and their least residues are cast into `F`. -/
def lagr (r : F) (u : ℕ) : F :=
  on * (((256 : Circuit.Ring.F)⁻¹.val : ℕ) : F) *
    ∏ i ∈ range 8, (1 + (r * (((Circuit.Ring.zetaAt u)⁻¹.val : ℕ) : F)) ^ 2 ^ i)

/-- The value a_p that check 1 reads. For p < 5 it is the sum over u < 256 of Lg_u LA[p][u], with Lg_u taken at r.
Otherwise it is a_5 = -2^13 sum_(u<256) r^u LA[5][u]. -/
def keyVal (T : ℕ → ℕ → BitVec 64) (p : ℕ) : F :=
  if p < 5 then ∑ u ∈ range 256, lagr on V.r u * la V n on T p u
  else -2 ^ 13 * ∑ u ∈ range 256, V.r ^ u * la V n on T 5 u

/-- The values `V` with `a p` put at index 11 + p of the field `v`, where the weights `ws` read it. Indices below 11 and
all other fields stay as in `V`. -/
def withKeys (a : ℕ → F) : ValsA F := { V with v := fun i => if i < 11 then V.v i else a (i - 11) }

/-- Check 1 of the ring check on the slot words `T`, with a_p given by `keyVal`. The claim (r^256 + 1) quot(r), taken
through the `n` slot rounds, equals sum_(l<64) r^l sum_m ws_m LS[m][l] - et sel Sr (524091 sum_(p<5) a_p + sum_(k<6)
wr^k i32), where m runs below 19 without 13. Here sel = sum_(j<s) eq(xs, j), Sr = sum_(u<256) r^u, the rows LS come
from `sigOf T`, and `i32` stands for 1/32. -/
def Check1 (T : ℕ → ℕ → BitVec 64) : Prop :=
  let a := keyVal V n on T
  rounds V.slotStep n ((V.r ^ 256 + 1) * ∑ u ∈ range 256, V.mq u * V.r ^ u) =
    ∑ l ∈ range 64, V.r ^ l * ∑ m ∈ (range 19).erase 13, (withKeys V a).ws n on i32 m * V.ls n (sigOf T) m l -
      V.et n on * ((∑ j ∈ range s, eqZ n V.xs j) * (∑ u ∈ range 256, V.r ^ u) *
        (524091 * ∑ p ∈ range 5, a p + ∑ k ∈ range 6, V.wR ^ k * i32))

/-- The batched claim sum_(i<11) phi^i A_i on the pair table. -/
def batch : F := ∑ i ∈ range 11, V.phi ^ i * V.v i

/-- The value y_q of query `q`, on the 32 pair rows alone. It is the sum over rows c from 37 to 68 and h < 4 of r^(64 h)
wc[c] times value 4 (c - 37) + h of the opened row. -/
def yq (q : ℕ) : F := ∑ c ∈ Ico 37 69, ∑ h ∈ range 4, V.r ^ (64 * h) * V.wc c * B.leaf q (4 * (c - 37) + h)

/-- Check 2 of the ring check, for `nq` queries. The claim `batch` + sum_(q<nq) mq^(nq-q) y_q, taken through the n + 6
rounds, equals fs (us R6 + sum_(q<nq) mq^(nq-q) X_q). Here R6 = prod_(k<6) (1 - xl_k + xl_k r^(2^k)) with xl_k = `B.y
(n + k)`, and X_q is `B.xq n q`. -/
def Check2 : Prop :=
  rounds B.regStep (n + 6) (batch V + ∑ q ∈ range nq, B.mu ^ (nq - q) * yq V B q) =
    B.f * (B.u * ∏ k ∈ range 6, (1 - B.y (n + k) + B.y (n + k) * V.r ^ 2 ^ k) +
      ∑ q ∈ range nq, B.mu ^ (nq - q) * B.xq n q)

/-- Check 3 of the ring check: us = sum_(x<s) eq(xk, x) eq(xs, x). The point xk is the first `n` coordinates of `B.y`. -/
def Check3 : Prop := B.u = ∑ x ∈ range s, eqZ n B.y x * eqZ n V.xs x

end Ring

/-- Coefficient `u` of row `c` of slot `x` in half `π` of the pair table. It is zero for the spare slots x < 16, and
`l.rows π x c u` otherwise. -/
def pairRow (l : KInner) (π : Fin 2) (x c u : ℕ) : ℤ := if x < 16 then 0 else l.rows π x c u

/-- The rows of the statement's list, in its order. Each is `rowOf` applied to the two components of an entry of `l.list`. -/
def rowsOf (l : KInner) : List Circuit.Unregistered.Row := l.list.map fun e => rowOf e.1 e.2

/-- Each slot j with 16 <= j < s satisfies the six ring equations `SixRows`. They relate the key rows that the slot's own
words hold (`ownRows`) to its plane block (`blockL`). -/
def RingRows (l : KInner) (T : ℕ → ℕ → BitVec 64) : Prop := ∀ j ∈ Ico 16 l.s, SixRows (ownRows (T j)) (blockL (T j))

/-- The equations of the ring digest hold modulo each of the two primes at each coefficient u < 256, with products
`Decode.mulX 256` taken modulo Y^256 + 1. For k < 16, the sum over slots 16 <= j < s and i < 11 of a<k - i> (from the
rows of `l.rows π j` that start at row 37) times digit i of the plane block of slot j equals part k of c1 as spare
slot k holds it. For k < 11 the same holds for b<k - i> (from the rows that start at row 53) and part k of c2 as spare
slot k holds it. -/
def Digest (l : KInner) (T : ℕ → ℕ → BitVec 64) : Prop :=
  ∀ π < 2, ∀ u < 256,
    (∀ k < 16, ∑ j ∈ Ico 16 l.s, ∑ i ∈ range 11, mulX 256 (turn (l.rows π j) 37 k i)
      (digit (blockL (T j)) i) u ≡ c1 (blockL (T k)) u [ZMOD qHalf π]) ∧
    ∀ k < 11, ∑ j ∈ Ico 16 l.s, ∑ i ∈ range 11, mulX 256 (turn (l.rows π j) 53 k i)
      (digit (blockL (T j)) i) u ≡ c2 (blockL (T k)) u [ZMOD qHalf π]

/-- For each spare slot k < 16, its plane block shows the digest words `l.clear k`, in the sense of `Decode.Shows`. -/
def Clear (l : KInner) (T : ℕ → ℕ → BitVec 64) : Prop := ∀ k < 16, Shows (blockL (T k)) (l.clear k)

section Predicates
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  (l : KInner) (n lr0 m1 nq s : ℕ)

/-- The condition on the items up to phi, in both halves. Check 1 holds on the slots of the table `a` of the oracle O1,
with s = `l.s`. The claim `batch` equals sum_(x<s) eq(xs, x) sum_c wc[c] R_x[c](r), where c runs from 37 to 68 and
R_x[c] has the coefficients `pairRow l π x c`. -/
def Middle (t : Items K) (a : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    Check1 V n l.s (onF π) (inv32 π) (slots β n lr0 a) ∧
      batch V = ∑ x ∈ range l.s, eqZ n V.xs x *
        ∑ c ∈ Ico 37 69, V.wc c * ∑ u ∈ range 256, (pairRow l π x c u : F π) * V.r ^ u

/-- The four checks of the ring check hold in both halves on the values of the items `t`. Check 1 reads the slots of the
table `a` of the oracle O1. Check 4 reads the integers `fInt` of the table `c` of the oracle O2, with X the adjoined
root that defines the half's field. -/
def Checks (t : Items K) (a c : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    let B := valsB β n nq π t
    Check1 V n s (onF π) (inv32 π) (slots β n lr0 a) ∧ Check2 V B n nq ∧ Check3 V B n s ∧
      B.Check4 n (AdjoinRoot.root _) (fInt β n m1 c π)

end Predicates

end Aggregate.Iop.Inner.Any
