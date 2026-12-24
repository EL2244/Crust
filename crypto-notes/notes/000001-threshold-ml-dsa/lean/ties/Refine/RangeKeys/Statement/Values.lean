import Refine.Nilas.Statement.Calls
import Refine.Nilas.Statement.Party
import Rust.RangeKeys.Types
/-!
# Range keys on bytes: oracles, sizes, shares and lots

The specification of the crate's parts, as functions on byte strings and on lists of values mod q. Parties are numbered
from 1, and a list with one entry for each party holds party i at place i - 1. A read x[i]! past the end of a list gives
zero or the empty list; the claims show that the code never makes such a read.
-/
noncomputable section
namespace Refine.RangeKeys.Spec
open Common Rust Classical
open Refine.Nilas (label first field padOf drawnVec weights used bodyBytes padBytes byteList)

/-- Nilas's oracles, the stream of G read as values mod q after a head of bytes, and ML-KEM-1024 on seeds and coins. -/
structure Oracles extends Refine.Nilas.Oracles where
  (values : Bytes → Bytes → ℕ → ℕ → Fq) (kemKey : Bytes → Bytes) (kemValid : Bytes → Bool)
  (encaps : Bytes → Bytes → Option (Bytes × Bytes)) (decaps : Bytes → Bytes → Bytes)
abbrev Vals := List Fq
abbrev Abort := range_keys.Abort
variable (O : Oracles)

/-! ## Strings -/

/-- The n entries from place a. -/
def cut {α : Type} (x : List α) (a n : ℕ) : List α := (x.drop a).take n
def zeros (n : ℕ) : Bytes := List.replicate n 0
/-- The first 64 bytes of G under a label. -/
def dig (lab : String) (x : Bytes) : Bytes := first (O.g (label lab) x) 64
/-- The first 32 bytes of G under a label. -/
def short (lab : String) (x : Bytes) : Bytes := first (O.g (label lab) x) 32
/-- n values of G under a label, after a head of bytes. -/
def vals (lab : String) (x : Bytes) (head n : ℕ) : Vals := (List.range n).map (O.values (label lab) x head)
def packedLen (n : ℕ) : ℕ := (23 * n + 7) / 8
/-- Values at 23 bits each, low end first, filled with zero bits to a whole byte. -/
def pack (v : Vals) : Bytes := le (packedLen v.length) (Nat.ofDigits (2 ^ 23) (v.map ZMod.val))
/-- n values that fill the bytes, lie below q and leave only zero bits. -/
def unpack (x : Bytes) (n : ℕ) : Except Abort Vals :=
  if x.length = packedLen n ∧ (∀ i < n, field 23 x i < q) ∧ number x < 2 ^ (23 * n) then
    .ok ((List.range n).map fun i => (field 23 x i : Fq)) else .error .Malformed
/-- A seed or an opening, at three bytes a value. -/
def seedBytes (v : Vals) : Bytes := v.flatMap fun x => le 3 x.val
/-- Each three bytes give a value below q. -/
def SeedsFit (x : Bytes) : Prop := ∀ j < x.length / 3, number (cut x (3 * j) 3) < q
/-- 1,280 values as a vector of five ring elements. -/
def vec5 (v : Vals) : Vec 5 Fq := fun i => v[i.val]!
/-- 1,536 values of b bits from the start of the bytes, mod q and mod 2^b. -/
def bodyOf (x : Bytes) : Vec 6 Fq := fun i => (field 23 x i : Fq)
def padFrom (b : ℕ) (x : Bytes) : Pad b := fun i => (field b x i : ZMod (2 ^ b))

/-! ## The group and the shape -/

/-- The parameter set of the identity keys, the committee, the hash of its list, Nilas's row and the matrix. -/
structure Group where (set : ℕ) (L : Nilas.Committee Bytes) (h : Bytes) (row : nilas.params.Row) (a : Rho × Mat)
namespace Group
variable (g : Group)
abbrev n : ℕ := g.L.n
def f : ℕ := (g.n - 1) / 3
def b : ℕ := g.row.w_bits.val
def quorum : ℕ := g.n - g.f
/-- What a state keeps in order to refuse another group: the seed of the matrix and the hash of the list. -/
def mark : Bytes := List.ofFn g.a.1 ++ g.h
/-- The revision, then the weights (mod 2^32), the width of a commitment, the radius of steering, the budget, the number of
offsets, the weight of a challenge and its worst charge, at four bytes each. The cap and all code rest on the revision, which is
set by hand. -/
def rule : Bytes := let w := g.row
  1 :: ([w.s1, w.s2, w.y1, w.y2].flatMap fun u => (List.ofFn (weights u)).flatMap fun x => le 4 (x % 2 ^ 32).toNat) ++
    le 4 g.b ++ le 4 w.radius.val ++ le 4 w.budget.val ++ le 4 16 ++ le 4 49 ++ le 4 2402
/-- The request begins with one flag, 0 or 1, for each party. -/
def Flagged (x : Bytes) : Prop := g.n ≤ x.length ∧ ∀ l < g.n, x[l]!.val ≤ 1
def parties : List ℕ := List.range' 1 g.n
def key (l : ℕ) : Bytes := g.L.keys[l - 1]!
def sigLen : ℕ := if g.set = 65 then 3309 else 4627
/-- Party l is among the f parties that follow dealer i in cyclic order. -/
def Streams (i l : ℕ) : Prop := 1 ≤ (l + g.n - i) % g.n ∧ (l + g.n - i) % g.n ≤ g.f
/-- The points that fix the polynomials of dealer i: zero, and the f parties that follow it. -/
def base (i : ℕ) : List ℕ := 0 :: (List.range g.f).map fun j => (i + j) % g.n + 1
def headerLen : ℕ := 128 + 64 * g.n + packedLen (8 * (g.f + 1))
def Rising (S : List ℕ) : Prop := Refine.Nilas.Rising g.n S
/-- The dates are in order and end with the list at the latest, and the note is short. -/
def Allows (τ : Nilas.Terms) : Prop := τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ g.L.last ∧ τ.free.length ≤ 255
/-- The identity key of party l signed m under the context. -/
def Signed (l : ℕ) (ctx : String) (m σ : Bytes) : Prop := O.verify g.set (g.key l) (Nilas.formatted (label ctx) m) σ = true
end Group

/-- The nonces wanted, and the spare nonce lots and key lots of a dealer. -/
structure Shape where (nonces spareNonces spareKeys : ℕ)
namespace Shape
variable (sh : Shape) (g : Group)
def bytes : Bytes := le 4 sh.nonces ++ le 2 sh.spareNonces ++ le 2 sh.spareKeys
def Fits : Prop := 1 ≤ sh.nonces ∧ sh.nonces ≤ g.row.cap.val ∧ sh.spareNonces < 1024 ∧ sh.spareKeys < 1024
def keyLots : ℕ := 1 + sh.spareKeys
def kept : ℕ := (sh.nonces * (g.f + 1) + g.n - 1) / g.n
def lots : ℕ := sh.keyLots + sh.kept g + sh.spareNonces
def spares : ℕ := sh.spareKeys + sh.spareNonces
/-- A lot deals 1,314 values, and eight masks follow the lots. -/
def values : ℕ := 1314 * sh.lots g + 8
/-- The place of the body of lot a among a dealer's bodies. -/
def bodyAt (a : ℕ) : ℕ := if a < sh.keyLots then 4416 * a else 4416 * sh.keyLots + 192 * g.b * (a - sh.keyLots)
/-- The nonces that p passing dealers give. -/
def usable (p : ℕ) : ℕ := min sh.nonces (p * sh.kept g / (g.f + 1))
end Shape

/-! ## Shares -/

/-- The Lagrange weights that carry values at the points to the value at x. -/
def lagrange (pts : Vals) (x : Fq) : Vals := (List.range pts.length).map fun j =>
  (∏ k ∈ (Finset.range pts.length).erase j, (x - pts[k]!)) * (∏ k ∈ (Finset.range pts.length).erase j, (pts[j]! - pts[k]!))⁻¹
/-- The weighted sum of rows, on the n places from place a. -/
def blend (rows : List Vals) (w : Vals) (a n : ℕ) : Vals :=
  (List.range n).map fun k => ∑ j ∈ Finset.range w.length, w[j]! * (rows[j]!)[a + k]!
def points (S : List ℕ) : Vals := S.map Nat.cast
/-- The holding of party l, from the rows at the base of dealer i. -/
def pointsAt (g : Group) (i : ℕ) (rows : List Vals) (l : ℕ) : Vals :=
  blend rows (lagrange (points (g.base i)) l) 0 rows[0]!.length
def inner (a b : Vals) : Fq := ∑ k ∈ Finset.range a.length, a[k]! * b[k]!
/-- Repeat r of a test on the listed lots, which reads each lot from place a on. -/
def score (v : Vals) (lots : List ℕ) (a : ℕ) (w : Vals) (r : ℕ) : Fq :=
  let base := r * (1314 + lots.length)
  ∑ j ∈ Finset.range lots.length,
    w[base + 1314 + j]! * inner (cut v (1314 * lots[j]! + a) (1314 - a)) (cut w (base + a) (1314 - a))
/-- The scores of a holding: for each of eight repeats, its mask plus the weighted sum of all lots. -/
def scores (v : Vals) (lots : ℕ) (w : Vals) : Vals :=
  (List.range 8).map fun r => v[1314 * lots + r]! + score v (List.range lots) 0 w r
def addVals (a b : Vals) : Vals := List.zipWith (· + ·) a b
def subVals (a b : Vals) : Vals := List.zipWith (· - ·) a b

/-! ## Lots -/

/-- The input of the commitment to lot a of dealer i. -/
def stem (sid : Bytes) (i a : ℕ) (op : Bytes) : Bytes := sid ++ le 1 i ++ le 2 a ++ op
def commitKey (sid : Bytes) (i a : ℕ) (op : Bytes) : Bytes × Vec 6 Fq :=
  let y := O.gq (label "range-keys/commit") (stem sid i a op); (List.ofFn y.1, y.2)
def commitNonce (b : ℕ) (sid : Bytes) (i a : ℕ) (op : Bytes) : Bytes × Pad b :=
  let s := O.g (label "range-keys/commit") (stem sid i a op); (first s 64, padOf b s)
/-- The opening and the short vector that a seed gives under two rows of weights. -/
def draw (sid : Bytes) (i a : ℕ) (σ : Bytes) (w₁ w₂ : Fin 6 → ℤ) : Vals × Pair :=
  let x := stem sid i a σ
  let n₁ := 4096 * used w₁ * 5
  let s := first (O.g (label "range-keys/draw") x) (n₁ + 4096 * used w₂ * 6)
  (vals O "range-keys/draw" x s.length 17, drawnVec 5 w₁ s 0, drawnVec 6 w₂ s n₁)
/-- A lot: seed, opening, short vector, digest and body. -/
structure Lot where (σ op : Vals) (x : Pair) (cm body : Bytes)
/-- The dealt values of a lot. -/
def Lot.values (t : Lot) : Vals := t.σ ++ t.op ++ List.ofFn (modq t.x.1)
variable (g : Group) (sh : Shape)
/-- Lot a of dealer i from the seed σ. -/
def form (sid : Bytes) (i a : ℕ) (σ : Vals) : Lot :=
  if a < sh.keyLots then
    let d := draw O sid i a (seedBytes σ) (weights g.row.s1) (weights g.row.s2)
    let y := commitKey O sid i a (seedBytes d.1)
    ⟨σ, d.1, d.2, y.1, bodyBytes (y.2 + image g.a.2 d.2)⟩
  else
    let d := draw O sid i a (seedBytes σ) (weights g.row.y1) (weights g.row.y2)
    let y := commitNonce O g.b sid i a (seedBytes d.1)
    ⟨σ, d.1, d.2, y.1, padBytes (y.2 + ShortLived.enc g.b (image g.a.2 d.2))⟩

/-- The first steps of a shuffle of P. -/
def shuffled (P : List ℕ) (d : ℕ → ℕ) : ℕ → List ℕ
  | 0 => P
  | j + 1 => let s := shuffled P d j; let r := j + d j % (P.length - j); (s.set r s[j]!).set j s[r]!
/-- What the first decision makes of a dealer's lots: the kept key lot, the spare lots and the kept nonce lots. -/
structure Sorted where (key : ℕ) (spare kept : List ℕ)
def sort (deal : Bytes) (i : ℕ) : Sorted :=
  let m := sh.kept g + sh.spareNonces
  let d := vals O "range-keys/spares" (deal ++ le 1 i) 0 (1 + m)
  let key := d[0]!.val % sh.keyLots
  let order := (shuffled (List.range m) (fun j => d[1 + j]!.val) m).map (sh.keyLots + ·)
  ⟨key, (List.range sh.keyLots).filter (· ≠ key) ++ order.take sh.spareNonces, order.drop sh.spareNonces⟩

/-- The passing dealers with their kept nonce lots, the number of nonces, and the lots in a nonce. -/
structure Layout where (dealers : List ℕ) (kept : List (List ℕ)) (nonces width : ℕ)
def layout (deal : Bytes) (P : List ℕ) : Layout :=
  ⟨P, P.map fun i => (sort O g sh deal i).kept, sh.usable g P.length, g.f + 1⟩
/-- The dealer and lot at place j of nonce v. -/
def Layout.place (y : Layout) (v j : ℕ) : ℕ × ℕ :=
  let x := v * y.width + j; let p := y.dealers.length; (y.dealers[x % p]!, (y.kept[x % p]!)[x / p]!)
/-- The digests that the openings of nonce v give, and the sum less their pads. -/
def Layout.opened (y : Layout) {b : ℕ} (sid : Bytes) (v : ℕ) (ops : Bytes) (sum : Pad b) : Bytes × Pad b :=
  let c j := commitNonce O b sid (y.place v j).1 (y.place v j).2 (cut ops (51 * j) 51)
  ((List.range y.width).flatMap fun j => (c j).1, sum - ∑ j ∈ Finset.range y.width, (c j).2)
/-- The sum less the pads of the key lots, if each opening holds values below q and gives its digest. -/
def openKey (sid : Bytes) (K lots : List ℕ) (cms ops : Bytes) (sum : Vec 6 Fq) : Except Abort (Vec 6 Fq) :=
  let c j := commitKey O sid K[j]! lots[j]! (cut ops (51 * j) 51)
  if ops.length ≠ 51 * K.length then .error .Malformed
  else if SeedsFit ops ∧ ∀ j < K.length, cut cms (64 * j) 64 = (c j).1 then .ok (sum - ∑ j ∈ Finset.range K.length, (c j).2)
  else .error .Opening
/-- The commitment hash and the challenge for the digest μ of a message and the rounded commitment w. -/
def challenge (mu : Bytes) (w : Pad g.b) : Bytes × (Fin 256 → ℤ) :=
  let ct := take 48 (O.h (mu ++ w1Encode (ShortLived.steered g.row.radius.val g.a.2 (ShortLived.dec w))))
  (ct, sampleInBall (O.h ct))

end Refine.RangeKeys.Spec
