import Pingo.Coin.Statement.Masks

/-! # Pingo: the entries of a proof and their integer masks

A signer proves by a relation on integers, the *entries* of its proof, that its score lies in a range that its earlier values
and the toss fix. Each entry `x` has a public
centre `x₀` and a size `m`. Its owner sends `v = x - x₀ + r` for a mask `r`, a sum of integer pieces over the sets of
signers without the owner. So the owner knows the mask, and each other signer holds a point of it. The value `v` travels
as a signed integer of a fixed length, `m + extra` bits, and this length is the only test of range.

This file names the 311 entries with their order, sizes and centres, collects them with the 128 coefficients of `κ` and
the 13 bit sums as the *shared values* of a proof, and says how values and points follow from what was sent.

**Model.** A piece is any integer under `17 W` in size for the step `W = 2^(m+43)`, which holds for each seed and
stream, and a piece of a bit sum is a bit. How pieces are read from streams and how they hide an entry is not stated
here.

**Premise.** All checkers read one list of pieces and one list of sent values. The first is property K1 of key generation, which
`Seeds.HonestPoints` turns into points, and the second comes from the view that the labels of the last round hash. With unlike
pieces the honest points share a value that no length bounds.

The places `index` give the order in which entries are sent and hashed. No claim of this folder reads an encoding, and the test
vector in `Witness.Vector` ties the order to the code. -/
noncomputable section
namespace Pingo.Relation
open Finset Coin

/-- The 258 entries of a leaf, which a signer fixes before the toss: the direction `a` and the integer `u`. -/
inductive Leaf
  | dir (t : Fin 257)
  | u
  deriving DecidableEq, Fintype

/-- The 53 later entries: the wrap `w`, the shell bits `e₁, …, e₁₅` (the bit `e_(l+1)` is `shell l`), the radius, the pad,
the product `ψ`, the gap `η`, the halves `t_l`, the carry `w'`, the roots for (R1), (R3), (R4), (R5) and (R6), and
`y₁`, `y₂`, `z` for (R9). -/
inductive Later
  | wrap
  | shell (l : Fin 15)
  | radius
  | pad
  | product
  | gap
  | half (l : Fin 13)
  | carry
  | root1 (j : Fin 3)
  | root3 (j : Fin 4)
  | root4 (j : Fin 3)
  | root5 (j : Fin 3)
  | root6 (j : Fin 3)
  | y1
  | y2
  | z
  deriving DecidableEq, Fintype

/-- The entries of a proof. -/
abbrev Entry := Leaf ⊕ Later

/-- The size `m` of an entry of the leaf. -/
def Leaf.size : Leaf → ℕ
  | dir _ => 9
  | u => 31

/-- The centre `x₀` of an entry of the leaf. -/
def Leaf.centre : Leaf → ℤ
  | dir _ => 0
  | u => 2 ^ 31

/-- The place of an entry of the leaf in the order of a proof. -/
def Leaf.index : Leaf → ℕ
  | dir t => t
  | u => 257

/-- The size `m` of a later entry. -/
def Later.size : Later → ℕ
  | wrap | shell _ | half _ | carry => 0
  | radius => 15
  | pad => 19
  | product => 57
  | gap => 63
  | root1 _ => 9
  | root3 j => if j = 0 then 31 else 16
  | root4 _ => 15
  | root5 _ | root6 _ => 11
  | y1 => 63
  | y2 => 32
  | z => 33

/-- The centre `x₀` of a later entry. -/
def Later.centre : Later → ℤ
  | radius => 2 ^ 16
  | pad => 2 ^ 19
  | carry => 1
  | _ => 0

/-- The place of a later entry in the order of a proof. -/
def Later.index : Later → ℕ
  | wrap => 258
  | shell l => 259 + l
  | radius => 274
  | pad => 275
  | product => 276
  | gap => 277
  | half l => 278 + l
  | carry => 291
  | root1 j => 292 + j
  | root3 j => 295 + j
  | root4 j => 299 + j
  | root5 j => 302 + j
  | root6 j => 305 + j
  | y1 => 308
  | y2 => 309
  | z => 310

/-- The size of an entry. -/
def Entry.size : Entry → ℕ := Sum.elim Leaf.size Later.size

/-- The centre of an entry. -/
def Entry.centre : Entry → ℤ := Sum.elim Leaf.centre Later.centre

/-- The place of an entry in the order of a proof. -/
def Entry.index : Entry → ℕ := Sum.elim Leaf.index Later.index

/-- The size of each coefficient of `κ`. Its centre is 0. -/
def kappaSize : ℕ := 14

/-- The shared values of one proof: the coefficients 0 to 127 of `κ`, the entries, and the sums `s_l` of the bits behind
the mask of the score. The prover holds them as integers, and a checker holds its points in the field. The same shape
serves for masks and for their pieces, where the last field still holds the bit sums or their bits. -/
@[ext] structure Shared (R : Type) where
  kappa : Fin 128 → R
  leaf : Leaf → R
  later : Later → R
  sums : Fin 13 → R

/-- The masked values that the owner sends: `κ` before the toss, and in its proof the leaf, which a root binds before the toss, and the later entries. -/
@[ext] structure Sent where
  kappa : Fin 128 → ℤ
  leaf : Leaf → ℤ
  later : Later → ℤ

variable {R R' : Type} {T f : ℕ}

/-- The value of an entry. -/
def Shared.entry (s : Shared R) : Entry → R := Sum.elim s.leaf s.later

/-- A function applied to each shared value. -/
def Shared.map (φ : R → R') (s : Shared R) : Shared R' :=
  ⟨fun t => φ (s.kappa t), fun e => φ (s.leaf e), fun e => φ (s.later e), fun l => φ (s.sums l)⟩

/-- Each shared value has the property `p`. -/
def Shared.All (s : Shared R) (p : R → Prop) : Prop :=
  (∀ t, p (s.kappa t)) ∧ (∀ e, p (s.leaf e)) ∧ (∀ e, p (s.later e)) ∧ ∀ l, p (s.sums l)

/-- The step `W` of the mask of an entry of size `m`. -/
def step (m : ℕ) : ℤ := 2 ^ (m + 43)

/-- `v` is a signed integer of `b` bits. -/
def Fits (b : ℕ) (v : ℤ) : Prop := -2 ^ (b - 1) ≤ v ∧ v < 2 ^ (b - 1)

/-- Each masked value has its length, `m + extra` bits for the size `m`. -/
structure Sent.Lengths (r : Row) (v : Sent) : Prop where
  kappa : ∀ t, Fits (kappaSize + r.extra) (v.kappa t)
  leaf : ∀ e, Fits (e.size + r.extra) (v.leaf e)
  later : ∀ e, Fits (e.size + r.extra) (v.later e)

/-- The pieces of a mask of size `m` that is known to `i` are under `17 W` in size. -/
def Short (i : Fin T) (m : ℕ) (p : Sets T f → ℤ) : Prop := ∀ U, i ∉ U.1 → |p U| < 17 * step m

/-- What holds for all seeds and streams: the pieces of each mask of the owner `i` are under `17 W` in size, and the
pieces of the bit sums are the bits `b`. -/
structure Shared.Pieces (i : Fin T) (b : Fin 13 → Sets T f → Bool) (p : Shared (Sets T f → ℤ)) : Prop where
  kappa : ∀ t, Short i kappaSize (p.kappa t)
  leaf : ∀ e, Short i e.size (p.leaf e)
  later : ∀ e, Short i e.size (p.later e)
  sums : ∀ l U, i ∉ U.1 → p.sums l U = (b l U).toNat

/-- What the owner sends for its values `x` under the masks `r`: `v = x - x₀ + r`. -/
def Shared.masked (x r : Shared ℤ) : Sent :=
  ⟨fun t => x.kappa t + r.kappa t, fun e => x.leaf e - e.centre + r.leaf e, fun e => x.later e - e.centre + r.later e⟩

/-- The shared values `v + x₀ - r` behind the sent values `v`, for masks or points of masks `r`. The bit sums are those
of `r`. -/
def Sent.unmasked [CommRing R] (v : Sent) (r : Shared R) : Shared R :=
  ⟨fun t => v.kappa t - r.kappa t, fun e => v.leaf e + e.centre - r.leaf e, fun e => v.later e + e.centre - r.later e,
    r.sums⟩

/-- The masks and bit sums of the owner `i`, as integers: each sums its pieces over the sets without `i`. -/
def masks (i : Fin T) (p : Shared (Sets T f → ℤ)) : Shared ℤ := p.map fun q => value (without i q)

/-- The integers that the sent values stand for. -/
def values (i : Fin T) (p : Shared (Sets T f → ℤ)) (v : Sent) : Shared ℤ := v.unmasked (masks i p)

/-- The points of signer `j`, which read only the pieces of the sets without `j`. -/
def points {F : Type} [Field F] (π : Places T F) (i : Fin T) (p : Shared (Sets T f → ℤ)) (v : Sent) (j : Fin T) :
    Shared F :=
  v.unmasked (p.map fun q => π.point (without i fun U => (q U : F)) j)

/-- For each shared value, the points `y` of the signers in `S` lie on one polynomial of degree at most `d` with the value
that `x` names at 0. -/
structure Shared.Shares {F : Type} [Field F] (π : Places T F) (S : Finset (Fin T)) (d : ℕ) (y : Fin T → Shared F)
    (x : Shared F) : Prop where
  kappa : ∀ t, π.Shares S d (fun j => (y j).kappa t) (x.kappa t)
  leaf : ∀ e, π.Shares S d (fun j => (y j).leaf e) (x.leaf e)
  later : ∀ e, π.Shares S d (fun j => (y j).later e) (x.later e)
  sums : ∀ l, π.Shares S d (fun j => (y j).sums l) (x.sums l)

/-- Each entry and each coefficient of `κ` lies within `k 2^m` of its centre, and each bit sum lies in `[0, n]`. -/
structure Shared.Within (k n : ℤ) (s : Shared ℤ) : Prop where
  kappa : ∀ t, |s.kappa t| ≤ k * 2 ^ kappaSize
  leaf : ∀ e, |s.leaf e - e.centre| ≤ k * 2 ^ e.size
  later : ∀ e, |s.later e - e.centre| ≤ k * 2 ^ e.size
  sums : ∀ l, 0 ≤ s.sums l ∧ s.sums l ≤ n

/-- `2^(b-1) + 17 n₀ W` over `2^m`, which is the same number for each size `m`. -/
def span (r : Row) : ℤ := 2 ^ (r.extra - 1) + 17 * r.sets * 2 ^ 43

/-- **The order of the entries.** The places of the entries are the numbers 0 to 310, each once, and the leaf takes the
first 258. -/
def Order : Prop := Set.BijOn Entry.index Set.univ (Set.Iio 311) ∧ Set.BijOn Leaf.index Set.univ (Set.Iio 258) ∧
  Fintype.card Entry = 311 ∧ Fintype.card Leaf = 258 ∧ Fintype.card Later = 53

/-- **Masking is undone.** The integers behind what an owner sends are its own values, if its bit sums are those of the
seeds. -/
def Undone : Prop := ∀ (T f : ℕ) (i : Fin T) (p : Shared (Sets T f → ℤ)) (x : Shared ℤ), x.sums = (masks i p).sums →
  values i p (x.masked (masks i p)) = x

/-- **The points share the values.** For all pieces and all sent values, the points of all `T` signers lie on polynomials
of degree at most `f` whose values at 0 are the integers behind the sent values, read in the field. -/
def PointsShare : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (i : Fin T) (p : Shared (Sets T f → ℤ))
  (v : Sent), Shared.Shares π univ f (points π i p v) ((values i p v).map (Int.cast : ℤ → F))

/-- **A length bounds an entry.** If `v` has `b` bits and the pieces of the mask are under `17 W`, then `v + x₀ - r` lies
within `2^(b-1) + n₀ (17 W - 1)` of the centre, for `n₀ = C(T - 1, f)`. -/
def EntryBound : Prop := ∀ (T f : ℕ) (i : Fin T) (m b : ℕ) (v : ℤ) (p : Sets T f → ℤ), Fits b v → Short i m p →
  |v - value (without i p)| ≤ 2 ^ (b - 1) + (T - 1).choose f * (17 * step m - 1)

/-- **Lengths bound all shared values**, whatever the seeds are, and the bit sums are those of the mask of the score. -/
def Bounded : Prop := ∀ (r : Row) (i : Fin r.T) (b : Fin 13 → Sets r.T r.f → Bool) (p : Shared (Sets r.T r.f → ℤ)) (v : Sent),
  1 ≤ r.extra → p.Pieces i b → v.Lengths r →
  (values i p v).Within (span r) r.sets ∧ ∀ l, (values i p v).sums l = bitSum i (b l)

end Pingo.Relation
