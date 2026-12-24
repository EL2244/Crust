import Refine.FrazilLarge.Statement.Keys
import Refine.Frazil.Statement.View
import Rust.FrazilLarge.Funs.View
/-! # Names, digests, Pick, weights and points

Sections 1 and 5 of specs/frazil-large.md: what signers and the coordinator compute alike. Pick is that of the base. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open _root_.Moulin (Digits phase)
open Refine.Frazil (Ident nameBytes under halves Chosen chosen IsPick IsDigits challengeBytes)

/-! ## Names and digests -/
def ident (x : view.Name) : Ident := (bytes x.batch.val, x.index.val)
/-- d_a, d₁ from d_a and the kit of each position, d₂, and the digest after a request for c bodies. -/
def attemptDigest (x : Ident) (w : Bytes) : Bytes := digest "frazil-large/attempt" (nameBytes 64 x ++ w)
def listDigest (g : Group) (S μ : Bytes) (coin : Ident) (l : List (Bytes × Ident)) : Bytes :=
  digest "frazil-large/list" (bytes g.kid.val ++ S ++ μ ++ nameBytes 64 coin ++ le 1 l.length ++ l.flatMap fun x => x.1 ++ nameBytes 64 x.2)
def numberDigest (d₁ coin challenges : Bytes) : Bytes := digest "frazil-large/number" (d₁ ++ coin ++ challenges)
def releaseDigest (d : Bytes) (c : ℕ) (numbers : Bytes) : Bytes := digest "frazil-large/release" (d ++ le 1 c ++ numbers)
/-- The chain at its start and after a key for next. -/
def chainStart (d : Bytes) (j : ℕ) (key : Bytes) : Bytes := digest "frazil-large/chain" (d ++ le 1 j ++ key)
def chainNext (ch key : Bytes) : Bytes := digest "frazil-large/next" (ch ++ key)
/-- The wrap, the lock and the cover of a body, on or off. -/
def wrapped (d : Bytes) (j : ℕ) (key x : Bytes) : Bytes := under (oracle "frazil-large/wrap" (d ++ le 1 j ++ key)) x
def locked (d : Bytes) (i j : ℕ) (key x : Bytes) : Bytes := under (oracle "frazil-large/lock" (d ++ le 1 i ++ le 1 j ++ key)) x
def hidden (d : Bytes) (i j : ℕ) (ch x : Bytes) : Bytes := under (oracle "frazil-large/body" (d ++ le 1 i ++ le 1 j ++ ch)) x
/-- The bytes of the terms of a body, and of a body. -/
def termsBytes (p : Profile) : ℕ := 32 * p.t.val * (1 + p.chain.toNat)
def bodyBytes (p : Profile) : ℕ := termsBytes p + 23 * bundles p / 8

/-! ## Pick -/
/-- y⁺, if the stream holds enough half-bytes under 9. -/
def shiftOf (κ d₁ : Bytes) (i : ℕ) : Option (Vec 5 ℤ) :=
  let t := oracle "frazil-large/shift" (κ ++ d₁ ++ le 1 i)
  if h : ∃ n, 1280 ≤ (halves t n).length then some fun k => 4 - ((halves t (Nat.find h))[k.val]! : ℤ) else none
/-- Pick at position i on the commitment w, with none inside if it fails. -/
def pickAt (g : Group) (μ κ d₁ : Bytes) (i : ℕ) (w : List ℕ) : Option (Option Chosen) :=
  (shiftOf κ d₁ i).map (chosen (matrix g) μ fun k => w[k.val]!)
def IsChosen (r : view.Picked) (x : Chosen) : Prop := Below Common.q r.shift.val x.shift ∧ IsPick r.pick x ∧ MoulinTables.Fit x.pick.c
def HasTable (t : moulin_core.pick.OffsetTable) (g : Group) : Prop := Refine.Moulin.Steer.TableIs t (matrix g)
/-- The list has n words, each under m. -/
def Sized {ty : UScalarTy} (n m : ℕ) (l : List (UScalar ty)) : Prop := l.length = n ∧ ∀ x ∈ l, x.val < m

/-! ## Weights and points -/
/-- The weight of rank j over the panel P at slot s. -/
def weightOver (ρ : Ring) (t : Terms) (P : List ℕ) (j s : ℕ) : Pt ρ :=
  ((P.filter (· ≠ j)).map fun l => slotAt ρ s - pointAt t ρ l).prod * Ring.inverse ((P.filter (· ≠ j)).map fun l => pointAt t ρ j - pointAt t ρ l).prod
/-- The traces Tr(z^(r + c)), and θ_b, with θ_* as number 4. -/
def gram : Mat := ⟨8, 8, fun r c => traceAt .Wide (r + c) 1⟩
def readRow (b c : ℕ) : ℤ := if b < 4 then laneOut .Wide b c else if c = 0 then 1 else 0
def theta (b : ℕ) : Pt .Wide := elem .Wide fun r => ∑ c ∈ Finset.range 8, (gram.inverse (2 ^ 64)).val r c * readRow b c
/-- The trace, under 2^64. -/
def traceOf (y : Pt .Wide) : ℕ := (traceAt .Wide 0 y % 2 ^ 64).toNat
/-- The 64 bytes of a point, the point in the first 64 bytes, and the point of eight words. -/
def pointBytes (y : Pt .Wide) : Bytes := (List.range 8).flatMap fun c => le 8 (coord .Wide y c).toNat
def pointOf (b : Bytes) : Pt .Wide := elem .Wide fun c => number ((b.drop (8 * c)).take 8)
def pointIn (a : Element) : Pt .Wide := elem .Wide fun c => (nats a.val).getD c 0
/-- The value at x of the polynomial through the values y at these nodes. -/
def through {R : Type} [CommRing R] (nodes y : List R) (x : R) : R := ∑ i ∈ Finset.range nodes.length, weightAt nodes x i * y.getD i 0
/-- The ranks whose points a keeper is given. -/
def givenTo (p : Profile) (keeper : ℕ) : List ℕ := (List.range (p.terms.f.val + 1)).filter (· ≠ keeper)

/-! ## Claims -/
/-- **Names, digests and covers.** -/
def Digests : Prop := Words64 →
  (∀ (x : view.Name) (n : Usize), n.val ≤ 64 → view.Name.bytes x n ⦃ r => bytes r.val = nameBytes n.val (ident x) ⦄) ∧
  (∀ p, Seated p → view.body_bytes p ⦃ r => r.val = bodyBytes p ⦄ ∧ ∀ j : Usize, view.given p j ⦃ r => nats r.val = givenTo p j.val ⦄) ∧
  (∀ x (w : Slice U8), view.attempt x w ⦃ r => bytes r.val = attemptDigest (ident x) (bytes w.val) ⦄) ∧
  (∀ g (S : Slice U8) (μ : Digest) coin (l : Slice (Digest × view.Name)), l.val.length < 2 ^ 32 → view.list g S μ coin l ⦃ r =>
    bytes r.val = listDigest g (bytes S.val) (bytes μ.val) (ident coin) (l.val.map fun x => (bytes x.1.val, ident x.2)) ⦄) ∧
  (∀ (d : Digest) (κ : Slice U8) (l : Slice view.Picked) x, l.val.length < 2 ^ 32 → List.Forall₂ IsChosen l.val x → view.number d κ l ⦃ r =>
    bytes r.val = numberDigest (bytes d.val) (bytes κ.val) (x.flatMap (challengeBytes ·.pick)) ⦄) ∧
  ∀ (d ch : Digest) (i j : Usize) (a b : Slice U8),
    view.release d i a ⦃ r => bytes r.val = releaseDigest (bytes d.val) i.val (bytes a.val) ⦄ ∧
    view.chain d j a ⦃ r => bytes r.val = chainStart (bytes d.val) j.val (bytes a.val) ⦄ ∧
    view.next ch a ⦃ r => bytes r.val = chainNext (bytes ch.val) (bytes a.val) ⦄ ∧
    view.wrap d j a b ⦃ r => bytes r.val = wrapped (bytes d.val) j.val (bytes a.val) (bytes b.val) ⦄ ∧
    view.lock d i j a b ⦃ r => bytes r.val = locked (bytes d.val) i.val j.val (bytes a.val) (bytes b.val) ⦄ ∧
    view.hide d i j ch b ⦃ r => bytes r.val = hidden (bytes d.val) i.val j.val (bytes ch.val) (bytes b.val) ⦄

/-- **Pick,** the product with A, and rd. -/
def Picks [X : frazil.Ext] : Prop := Real X →
  (∀ (v : Slice U32) (x : Vec 6 Common.Fq), Below Common.q v.val x → view.phases v ⦃ r => IsDigits r.val (phase x) ⦄) ∧ ∀ g, FitGroup g →
  view.offsets g ⦃ t => HasTable t g ⦄ ∧
  (∀ (v : Slice U32) x, Below Common.q v.val x → view.times g v ⦃ r => Below Common.q r.val ((matrix g).app x) ⦄) ∧
  ∀ t (μ d₁ : Digest) (κ : Slice U8) (i : Usize) (w : Slice U16) y, HasTable t g → Sized 1536 (2 ^ 14) w.val →
    pickAt g (bytes μ.val) (bytes κ.val) (bytes d₁.val) i.val (nats w.val) = some y →
    view.picked (g, t) (μ, κ, d₁) i w ⦃ r => Option.Rel IsChosen r y ⦄

/-- **Points and weights** of ranks under N, in each ring but the widest. -/
def Weights : Prop := Each fun B ρ => ρ ≠ .Huge → ∀ p, Seated p → ∀ P : Slice Usize, (∀ l ∈ P.val, l.val < p.terms.n.val) →
  view.nodes B p P ⦃ r => AreElems ρ r.val ((nats P.val).map (pointAt p.terms ρ)) ⦄ ∧
  ∀ j count : Usize, j.val < p.terms.n.val → count.val ≤ 256 →
    view.weights B p P j count ⦃ r => AreElems ρ r.val ((List.range count.val).map (weightOver ρ p.terms (nats P.val) j.val)) ⦄

/-- **Points modulo 2^64.** Each eight words are a point. θ_b reads lane b through the trace, and θ_* reads coordinate 0. -/
def Points : Prop := Words64 → view.readers ⦃ r => AreElems .Wide r.val ((List.range 5).map theta) ⦄ ∧
  (∀ b < 5, ∀ y, (traceOf (theta b * y) : ZMod (2 ^ 64)) = (∑ c ∈ Finset.range 8, readRow b c * coord .Wide y c : ℤ)) ∧
  (∀ a : Element, IsElem .Wide a (pointIn a) ∧ view.trace a ⦃ r => r.val = traceOf (pointIn a) ⦄ ∧
    view.put_point a ⦃ r => bytes r.val = pointBytes (pointIn a) ⦄) ∧
  (∀ b : Slice U8, 64 ≤ b.val.length → view.take_point b ⦃ r => pointIn r = pointOf (bytes b.val) ⦄) ∧
  (∀ y b, pointOf (pointBytes y ++ b) = y ∧ (pointBytes y).length = 64) ∧
  ∀ w x : Slice Element, x.val.length ≤ w.val.length →
    view.combine w x ⦃ r => pointIn r = (List.zipWith (· * ·) (w.val.map pointIn) (x.val.map pointIn)).sum ⦄

end Refine.FrazilLarge
