import Refine.SeedEngine.Statement.Long
/-! # Residues modulo the large prime and the field of P^6 elements

Section 1 of specs/frazil.md, and the calls of large.rs. -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Polynomial _root_.SeedEngine
open Common (Bytes)
open Refine.Mldsa (Gives read)

abbrev P : ℕ := 60392640 * q + 1
abbrev Fp := ZMod P
/-- The field F_P[X] / (X^6 - 31). -/
abbrev Six := AdjoinRoot (X ^ 6 - C 31 : Fp[X])
/-- The element X, and a residue as an element. -/
def genS : Six := AdjoinRoot.root _
def inSix (a : Fp) : Six := AdjoinRoot.of _ a
/-- The point of holder j, and the nodes of the check. -/
def pointP (j : ℕ) : Fp := (j + 1 : ℕ)
def nodeSix (i : ℕ) : Six := i
/-- The element with these six coefficients, lowest first, and the coefficients of an element. -/
def sixFrom (l : List ℕ) : Six := ∑ i ∈ range 6, (l[i]! : Six) * genS ^ i
def sixCoeffs (y : Six) : List ℕ := Classical.epsilon fun l => l.length = 6 ∧ (∀ x ∈ l, x < P) ∧ sixFrom l = y

/-! ## Byte forms and draws -/
/-- Residues in 49 bits each, and the 37 bytes of an element. -/
def pBytes (l : List Fp) : Bytes := pack 49 (l.map ZMod.val)
def sixBytes (y : Six) : Bytes := pack 49 (sixCoeffs y)
/-- The residues that the bytes hold, unless they have another length, a fill bit is set or a value is P or more. -/
def unpackP (count : ℕ) (b : Bytes) : Option (List ℕ) := (unpack 49 count b).filter fun l => ∀ x ∈ l, x < P
/-- Strings of eight bytes give values modulo m if they lie under this multiple of m. -/
def room (m : ℕ) : ℕ := (2 ^ 64 - 1) / m * m
/-- BelowP from place i on: the value and the next place, if a string under the bound follows. -/
def belowP (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  open Classical in
  if h : ∃ k, number (read t (i + 8 * k) 8) < room P then some (number (read t (i + 8 * Nat.find h) 8) % P, i + 8 * Nat.find h + 8)
  else none
/-- n values in turn. -/
def manyBelowP (t : Tape) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (belowP t i).bind fun a => (manyBelowP t n a.2).map fun b => (a.1 :: b.1, b.2)

/-! ## Readings -/
/-- All words lie under P. -/
def RedP (l : List U64) : Prop := ∀ x ∈ l, x.val < P
def resP (x : U64) : Fp := x.val
/-- The word r is the residue y. -/
def IsP (r : U64) (y : Fp) : Prop := r.val < P ∧ resP r = y
/-- Six words as an element. -/
def elSix (a : Array U64 6#usize) : Six := sixFrom (nats a.val)
def elsSix (l : List (Array U64 6#usize)) : List Six := l.map elSix
def RedSix (l : List (Array U64 6#usize)) : Prop := ∀ a ∈ l, RedP a.val
/-- The words r are the element y. -/
def IsSix (r : Array U64 6#usize) (y : Six) : Prop := RedP r.val ∧ elSix r = y

/-! ## Claims -/
/-- **The rings are those of specs/frazil.md.** P is a prime of 49 bits, Six is a field with P^6 elements, the nodes are distinct, and the
points of up to 32 holders are those of the model. The reading of six words loses nothing. -/
def Fields : Prop :=
  P.Prime ∧ 2 ^ 48 < P ∧ P < 2 ^ 49 ∧ IsField Six ∧ Nat.card Six = P ^ 6 ∧ genS ^ 6 = 31 ∧ Nodes nodeSix ∧
  (∀ n ≤ 32, ∃ π : Points (Fin n) Fp, ∀ j, π.x j = pointP j) ∧
  (∀ y, (sixCoeffs y).length = 6 ∧ (∀ x ∈ sixCoeffs y, x < P) ∧ sixFrom (sixCoeffs y) = y) ∧
  ∀ a : Array U64 6#usize, RedP a.val → sixCoeffs (elSix a) = nats a.val

/-- Residues, their points and weights. -/
def InP : Prop := large.P ⦃ r => r.val = P ⦄ ∧ large.ROOM ⦃ r => r.val = room P ⦄ ∧
  (∀ x : U128, large.reduce_long x ⦃ r => r.val = x.val % P ⦄ ∧ (x.val < 2 ^ 110 → large.reduce x ⦃ r => r.val = x.val % P ⦄)) ∧
  (∀ a b : U64, a.val * b.val < 2 ^ 110 → large.mul a b ⦃ r => IsP r (resP a * resP b) ⦄) ∧
  (∀ a b : U64, a.val < P → (b.val < P → large.add a b ⦃ r => IsP r (resP a + resP b) ⦄ ∧ large.sub a b ⦃ r => IsP r (resP a - resP b) ⦄) ∧
    (b.val < 2 ^ 49 → large.power a b ⦃ r => IsP r (resP a ^ b.val) ⦄) ∧ large.inverse a ⦃ r => IsP r (Ring.inverse (resP a)) ⦄) ∧
  ∀ (U : U32) (j : Usize), j.val < 32 →
    large.phi U j ⦃ r => IsP r (phi pointP 0 U.val j.val) ⦄ ∧ large.lagrange U j ⦃ r => IsP r (weight pointP 0 U.val j.val) ⦄

/-- The field of P^6 elements. -/
def InSix : Prop := large.Six.Insts.CoreDefaultDefault.default ⦃ r => IsSix r 0 ⦄ ∧
  (∀ v : Slice U64, 6 ≤ v.val.length → large.Six.of v ⦃ r => r.val = v.val.take 6 ⦄) ∧
  (∀ v : Slice U64, large.elements v ⦃ r => r.val.map (·.val) = (List.range (v.val.length / 6)).map fun i => (v.val.drop (6 * i)).take 6 ⦄) ∧
  ∀ (a b : large.Six) (c : U64), RedP a.val → RedP b.val → c.val < P → large.Six.embed c ⦃ r => IsSix r (inSix (resP c)) ⦄ ∧
    large.Six.plus a b ⦃ r => IsSix r (elSix a + elSix b) ⦄ ∧ large.Six.minus a b ⦃ r => IsSix r (elSix a - elSix b) ⦄ ∧
    large.Six.times a b ⦃ r => IsSix r (elSix a * elSix b) ⦄ ∧ large.Six.scale a c ⦃ r => IsSix r (elSix a * inSix (resP c)) ⦄

/-- The draws return if the stream holds enough strings under the bound. -/
def Draws : Prop := ∀ st t i, Gives st t i →
  (∀ x j, belowP t i = some (x, j) → large.draw st ⦃ r st' => r.val = x ∧ Gives st' t j ⦄) ∧
  ∀ l j, manyBelowP t 6 i = some (l, j) → large.Six.draw st ⦃ r st' => nats r.val = l ∧ RedP r.val ∧ Gives st' t j ⦄

/-- The readers return on all bytes, for counts under 2^56. The writer appends to vectors under 2^60 bytes. -/
def OnBytes : Prop := Words64 → large.Six.BYTES.val = 37 ∧
  (∀ (b : Slice U8) (count : Usize), count.val < 2 ^ 56 →
    large.take b count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP count.val (bytes b.val))) ⦄ ∧
    large.Six.decode b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) ⦄) ∧
  ∀ (out : alloc.vec.Vec U8) (a : large.Six), out.val.length < 2 ^ 60 → RedP a.val →
    large.Six.encode a out ⦃ r => bytes r.val = bytes out.val ++ sixBytes (elSix a) ⦄

/-- add takes the next pad of stream i by BelowP, and leaves the other streams where they are. -/
def AddsPads : Prop := Words64 → ∀ p n t next (i : Usize) (plus : Bool), Holds p n t next → i.val < n →
  ∀ (x : alloc.vec.Vec U64) l j, j ≤ 2 ^ 56 → RedP x.val → manyBelowP (t i.val) x.val.length (next i.val) = some (l, j) →
    pads.Pads.add p i (.Large x) plus ⦃ p' r =>
      ∃ y, r = .Large y ∧ nats y.val = moved P plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄

end Refine.SeedEngine.Large
