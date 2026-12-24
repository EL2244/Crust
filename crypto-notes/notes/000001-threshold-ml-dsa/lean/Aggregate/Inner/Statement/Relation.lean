import Aggregate.Inner.Statement.Modulus
import Aggregate.Inner.Statement.Unpack
/-! # The digest over a module of degree 256: definitions and statements

This module restates the extractable digest of ML-DSA-65 signatures for a general shape over the ring Z_P[Y]/(Y^256 +
1), with rank `k`, width `w` and `s0` spare slots; the public scheme uses rank 16, width 2 and 64 spare slots. It
defines where the digest entries sit in spare slots and in the digest words, the statement of an inner proof, good
slot tables and the inner relation of section 6 of specs/moraine-two-layer.md. It then defines trapdoors, the ranges of the noise and
a decoder after section 5 of specs/extractable-digest.md, as well as key matrices.
Its two statements cover
the split of a sum into an entry and a remainder, and the witness
from a good table. -/
open Aggregate.Circuit.Ring Aggregate.Iop.RingPair

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Decode hiding Shard Derived Digits Ok InRanges Shows vals phase

/-- The shape of a digest. `k` is the rank of the upper block, `w` is the width (the count of matrix columns), and `s0` is
the count of spare slots. -/
structure Shape where (k w s0 : ℕ)

/-- The shape of the public scheme: rank 16, width 2 and 64 spare slots. -/
def pinned : Shape := ⟨16, 2, 64⟩

namespace Shape
variable (s : Shape)

/-- The count of groups, (10 + w) / w, which equals ceil(11 / w) for w > 0. Digit i lies in group i mod `g`, at column i /
`g` of the key's matrix. -/
def g : ℕ := (10 + s.w) / s.w
/-- The count of a digest's entries, `g` times `k` plus 11. At the pinned shape this is 107. -/
def E : ℕ := s.g * s.k + 11
/-- `group` gives the group and `row` gives the matrix row of digest entry ρ. Entry k γ + t, for γ < g and t < k, has
group γ and row t. Entry g k + i has group i mod g, the group of digit i, and row k + i / g. -/
def group (ρ : ℕ) : ℕ := if ρ < s.g * s.k then ρ / s.k else (ρ - s.g * s.k) % s.g
@[inherit_doc group]
def row (ρ : ℕ) : ℕ := if ρ < s.g * s.k then ρ % s.k else s.k + (ρ - s.g * s.k) / s.g

/-- Coefficient u of row t of the matrix `M` times group γ of the digits `d`. It sums, over columns c < w, the product mod
Y^256 + 1 of entry (t, c) with digit γ + g c. -/
def dot (M : ℕ → ℕ → ℕ → ℤ) (d : ℕ → ℕ → ℤ) (γ t u : ℕ) : ℤ :=
  ∑ c ∈ range s.w, mulX 256 (M t c) (d (γ + s.g * c)) u

end Shape

/-- The sum in the plane block `L` of a spare slot that holds digest entry ρ. It is `c1 L` for even ρ and `c2 L` for odd
ρ. -/
def held (L : ℕ → W) (ρ : ℕ) : ℕ → ℤ := if ρ % 2 = 0 then c1 L else c2 L

/-- The first word of the plane block that holds the digest words of entry ρ. This is word 144 for even ρ and word 304 for
odd ρ, the starts of blocks 9 to 14 and 19 to 24 of 16 words. -/
def start (ρ : ℕ) : ℕ := 16 * (9 + 10 * (ρ % 2))

/-- The plane block `L` shows the digest words of entry ρ. For each y < 96, word `start` ρ + y of `L` equals word 96 ρ + y
of `words`. -/
def Shows (L words : ℕ → W) (ρ : ℕ) : Prop := ∀ y < 96, L (start ρ + y) = words (96 * ρ + y)

/-- Entry ρ of the digest, as read from the digest words. It applies `held` to a plane block that holds the 96 words of
entry ρ at their place and zeros elsewhere. -/
def elem (words : ℕ → W) (ρ : ℕ) : ℕ → ℤ :=
  held (fun x => if start ρ ≤ x ∧ x < start ρ + 96 then words (96 * ρ + (x - start ρ)) else 0) ρ

/-- The part of the sum held for entry ρ that the digest words do not show. It is lo_0 for even ρ or hi_0 for odd ρ, plus
64 times bits 0 to 15 of Z(1) or Z(3). -/
def rest (L : ℕ → W) (ρ u : ℕ) : ℤ :=
  (if ρ % 2 = 0 then loD L 0 u else hiD L 0 u) + 64 * bits L (20 + 40 * (ρ % 2)) 16 u

/-- The keys of one shard and their matrices. `nKeys` is the count of keys, `pk` i holds the bytes of the key at offset i,
and `absent` holds the bytes of the absent key. `M` i t c is the entry in row t and column c of the matrix of offset
i. -/
structure Shard where
  nKeys : ℕ
  pk : ℕ → List Octet
  absent : List Octet
  M : ℕ → ℕ → ℕ → ℕ → ℤ

/-- The statement of an inner proof. `R` π i c is row c of offset i in half π of the key table, and `bm` holds the set
offsets. `msg` i is the message of offset i, and `words` lists the digest words. -/
structure InnerStmt where
  R : ℕ → ℕ → ℕ → ℕ → ℤ
  bm : Finset ℕ
  msg : ℕ → List Octet
  words : ℕ → W

variable (s : Shape) (eA : List Octet → Fin 6 → Fin 5 → Ring.V)

/-- The slot of set offset i: `s0` plus the count of set offsets below i. -/
def InnerStmt.slot (l : InnerStmt) (i : ℕ) : ℕ := s.s0 + #{j ∈ l.bm | j < i}

/-- The key table of `l` is derived from the shard `S`: `keys` says that, for each set offset i, rows 0 to 35 of half 0
come from the key at i (the absent key if i is `nKeys` or more) and row 36 of half 0 is `rowTR` at i. `entries` says
that, for each set offset, each half π, t < k + w and c < w, row 37 + w t + c holds entry (t, c) of that offset's
matrix, reduced mod `qHalf` π. `sizes` says that each key at an offset below `nKeys` has 1,952 bytes and each message
of a set offset has at most 207 bytes. -/
structure Derived (S : Shard) (l : InnerStmt) : Prop where
  keys : ∀ i ∈ l.bm, ∀ (k : Fin 6), ∀ u < 256,
    let key := pkDecode (if i < S.nKeys then S.pk i else S.absent)
    (∀ m : Fin 5, l.R 0 i (5 * k + m) u = coef (rep (intt (eA key.1 k m))) u) ∧
      l.R 0 i (30 + k) u = coef (fun n => -2 ^ 13 * key.2 k n % q) u ∧
      l.R 0 i 36 u = rowTR ⟨S.nKeys, S.pk, S.absent, 0, 0⟩ i u
  entries : ∀ π < 2, ∀ i ∈ l.bm, ∀ t < s.k + s.w, ∀ c < s.w, ∀ u < 256,
    l.R π i (37 + s.w * t + c) u = S.M i t c u % qHalf π
  sizes : (∀ i < S.nKeys, (S.pk i).length = 1952) ∧ ∀ i ∈ l.bm, (l.msg i).length ≤ 207

/-- The table `T` of slots is good. The slot of each set offset meets the slot circuit and its ring rows. In each half,
for each entry ρ below `E`, the sum over set offsets of matrix rows times digits agrees mod q_π with the sum held in
spare slot ρ / 2, and that slot shows entry ρ's digest words. -/
structure Good (l : InnerStmt) (T : ℕ → ℕ → W) : Prop where
  circuit : ∀ i ∈ l.bm, (slotCirc (l.msg i)).check (T (l.slot s i))
  ring : ∀ i ∈ l.bm, RingRows (l.R 0 i) (blk (T (l.slot s i)))
  rows : ∀ π < 2, ∀ ρ < s.E, ∀ u < 256,
    ∑ j ∈ l.bm, s.dot (fun t c => l.R π j (37 + s.w * t + c)) (digit (blk (T (l.slot s j))))
      (s.group ρ) (s.row ρ) u ≡ held (blk (T (ρ / 2))) ρ u [ZMOD qHalf π]
  clear : ∀ ρ < s.E, Shows (blk (T (ρ / 2))) l.words ρ

/-- A digit vector: every coefficient of digit i lies from 0 to `bound` i, for every i. -/
def Digits (d : ℕ → ℕ → ℤ) : Prop := ∀ i, ∀ u < 256, 0 ≤ d i u ∧ d i u ≤ bound i

/-- One remainder for each digest entry ρ below `E`, with coefficients from 0 to 4,195,894. -/
def Rests (τ : ℕ → ℕ → ℤ) : Prop := ∀ ρ < s.E, ∀ u < 256, 0 ≤ τ ρ u ∧ τ ρ u ≤ 4195894

/-- The inner relation over the module, with `d` j the digits of offset j and `τ` the remainders. For each set offset the
digits lie within their bounds and `V` accepts their unpacking under its key and message, and the remainders lie in
range. Each digest entry plus its remainder equals, mod P, the sum over set offsets of matrix times digits. -/
structure Witness (S : Shard) (l : InnerStmt) (d : ℕ → ℕ → ℕ → ℤ) (τ : ℕ → ℕ → ℤ) : Prop where
  digits : ∀ j ∈ l.bm, Digits (d j)
  rests : Rests s τ
  signs : ∀ j ∈ l.bm, Decode.V eA (S.pk j) (l.msg j) (unpack eA (S.pk j) (l.msg j) (ofParts (d j)))
  rows : ∀ ρ < s.E, ∀ u < 256, elem l.words ρ u + τ ρ u ≡
    ∑ j ∈ l.bm, s.dot (S.M j) (d j) (s.group ρ) (s.row ρ) u [ZMOD Decode.P]

/-- A trapdoor. `star` is the marked index or none, `σ` r t is entry (r, t) of the secret K, and `E` j is the error matrix
of index j. -/
structure Trapdoor where
  star : Option ℕ
  σ : ℕ → ℕ → ℕ → ℤ
  E : ℕ → ℕ → ℕ → ℕ → ℤ

/-- Coefficient u of the product of row i / g of the secret `σ` with the entries k (i mod g) + t of `f`, for t < k. These
are the entries of digit i's group in rows below k. `phase` applies it to the digest entries, and `noise` applies it
to the remainders. -/
def opened (σ : ℕ → ℕ → ℕ → ℤ) (f : ℕ → ℕ → ℤ) (i u : ℕ) : ℤ :=
  ∑ t ∈ range s.k, mulX 256 (σ (i / s.g) t) (f (s.k * (i % s.g) + t)) u

/-- The noise at coefficient u of digit i, over the integers. It sums the error matrices times the digits over the set
offsets, adds the secret times the remainders, and subtracts the remainder of entry g k + i. -/
def noise (bm : Finset ℕ) (ce : Trapdoor) (d : ℕ → ℕ → ℕ → ℤ) (τ : ℕ → ℕ → ℤ) (i u : ℕ) : ℤ :=
  ∑ j ∈ bm, s.dot (ce.E j) (d j) (i % s.g) (i / s.g) u + opened s ce.σ τ i u - τ (s.g * s.k + i) u

/-- The set of values of the noise at coefficient u of digit i. It ranges over all digit vectors within their bounds and
all remainders in range. -/
def vals (bm : Finset ℕ) (ce : Trapdoor) (i u : ℕ) : Set ℤ :=
  {y | ∃ d τ, (∀ j ∈ bm, Digits (d j)) ∧ Rests s τ ∧ y = noise s bm ce d τ i u}

/-- The least value of the noise's range. `width` is its greatest value less its least value. -/
noncomputable def least (bm : Finset ℕ) (ce : Trapdoor) (i u : ℕ) : ℤ := sInf (vals s bm ce i u)
@[inherit_doc least]
noncomputable def width (bm : Finset ℕ) (ce : Trapdoor) (i u : ℕ) : ℤ :=
  sSup (vals s bm ce i u) - least s bm ce i u

/-- The trapdoor `ce` holds for the set offsets `bm`. Each set offset j lies below `nKeys`, and the lower w rows of its
matrix equal, mod P, `σ` times its upper rows plus `E` j, plus Lambda at coefficient 0 of the diagonal if `star` is j.
Each range of digits i < 11 has a width below Lambda. -/
def Valid (S : Shard) (bm : Finset ℕ) (ce : Trapdoor) : Prop :=
  (∀ j ∈ bm, j < S.nKeys ∧ ∀ r < s.w, ∀ c < s.w, ∀ u < 256, S.M j (s.k + r) c u ≡
    ∑ t ∈ range s.k, mulX 256 (ce.σ r t) (S.M j t c) u + ce.E j r c u +
      (if ce.star = some j ∧ r = c ∧ u = 0 then Δ else 0) [ZMOD Decode.P]) ∧
  ∀ i < 11, ∀ u < 256, width s bm ce i u < Δ

/-- The phase at coefficient u of digit i, read from the digest words. It is entry g k + i less the secret's row times the
entries of the digit's group. -/
def phase (words : ℕ → W) (ce : Trapdoor) (i u : ℕ) : ℤ :=
  elem words (s.g * s.k + i) u - opened s ce.σ (elem words) i u

/-- The digit vector `d` lies in the ranges. For each digit i < 11 and coefficient u, the phase less Lambda times `d` i u
equals, mod P, a value from the range's least value to its greatest. -/
def InRanges (l : InnerStmt) (ce : Trapdoor) (d : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < 11, ∀ u < 256, ∃ y, least s l.bm ce i u ≤ y ∧ y ≤ least s l.bm ce i u + width s l.bm ce i u ∧
    phase s l.words ce i u - Δ * d i u ≡ y [ZMOD Decode.P]

/-- Some digit vector fits the trapdoor. It lies within its bounds and in the ranges, and it is zero if `star` names no
set offset. If `star` names a set offset, `V` accepts its unpacking under that offset's key and message. -/
def Ok (S : Shard) (l : InnerStmt) (ce : Trapdoor) : Prop :=
  ∃ d, Digits d ∧ InRanges s l ce d ∧
    ((∀ j ∈ l.bm, ce.star ≠ some j) → ∀ i, ∀ u < 256, d i u = 0) ∧
    ∀ j ∈ l.bm, ce.star = some j →
      Decode.V eA (S.pk j) (l.msg j) (unpack eA (S.pk j) (l.msg j) (ofParts d))

/-- The phase less the range's least value, reduced mod P. -/
noncomputable def shifted (l : InnerStmt) (ce : Trapdoor) (i u : ℕ) : ℤ :=
  (phase s l.words ce i u - least s l.bm ce i u) % Decode.P

/-- The decoder for digits i < 11 divides `shifted` by Lambda and rounds down. It gives 0 for i from 11 on. -/
noncomputable def decode (l : InnerStmt) (ce : Trapdoor) (i u : ℕ) : ℤ :=
  if i < 11 then shifted s l ce i u / Δ else 0

instance : NeZero RingPair.P := ⟨by decide⟩

/-- An element of the ring Z_P[Y]/(Y^256 + 1), given by its 256 coefficients as residues below P. `int` gives these
coefficients as integers, with zero from place 256 on.
-/
abbrev Elt : Type := Fin 256 → Fin RingPair.P
@[inherit_doc Elt]
def int (a : Elt) : ℕ → ℤ := fun u => if h : u < 256 then (a ⟨u, h⟩ : ℕ) else 0

/-- `grid f r c` reads a table `f` of `a` rows and `b` columns at the natural numbers `r` and `c`. It gives the
coefficient function of that entry, and the zero function when `r` or `c` lies outside the table. -/
def grid {a b : ℕ} (f : Fin a → Fin b → ℕ → ℤ) (r c : ℕ) : ℕ → ℤ :=
  if h : r < a ∧ c < b then f ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

/-- A key's matrix at shape `s`. The first component holds the upper block of k rows and w columns, and the second holds
the lower block of w rows and w columns, with entries in `Elt`. -/
abbrev Mat : Type := (Fin s.k → Fin s.w → Elt) × (Fin s.w → Fin s.w → Elt)

/-- `entry s m t` gives row `t` of the key matrix `m`, as integer coefficient functions indexed by column. Rows `t < k`
come from the upper block G, and rows `k` to `k + w - 1` come from the lower block G' at row `t - k`. Each coefficient
is its residue below P, and the result is zero outside the matrix. -/
def entry (m : Mat s) (t : ℕ) : ℕ → ℕ → ℤ :=
  if t < s.k then grid (fun t c => int (m.1 t c)) t else grid (fun r c => int (m.2 r c)) (t - s.k)

/-- Let a block `L` of a spare slot show the 96 digest words of element `ρ`, as `Shows` states. Then at each coefficient
`u` below 256, the sum `held L ρ u` equals the element `elem words ρ u` read from the digest words plus the hidden
part `rest L ρ u`. That remainder lies between 0 and 4,195,894, the bound that the relation allows. -/
def SplitStmt : Prop :=
  ∀ (L words : ℕ → W) (ρ : ℕ), Shows L words ρ → ∀ u < 256,
    held L ρ u = elem words ρ u + rest L ρ u ∧ 0 ≤ rest L ρ u ∧ rest L ρ u ≤ 4195894

/-- It takes any shape of positive width, a key table derived from the shard and a good table of slots. Then every set
offset lies below `nKeys`, so no set offset uses the absent key. The digits in the slot of each set offset, with the
remainders `rest` from spare slot ρ / 2, form a witness of the inner relation. -/
def TableStmt : Prop :=
  ∀ s eA S l T, 0 < s.w → Derived s eA S l → Good s l T → (∀ j ∈ l.bm, j < S.nKeys) ∧
    Witness s eA S l (fun j => digit (blk (T (l.slot s j)))) fun ρ => rest (blk (T (ρ / 2))) ρ

end Aggregate.Iop.Mod
