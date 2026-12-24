import Refine.LargeEngine.Statement.Rings
import Rust.LargeEngine.Funs
/-! # How values of the crate large-engine read as values of the specification

In f x ⦃ r => P r ⦄ the call returns some r for which P r holds, so it ends with no panic, overflow or index out of range. Code that is
generic in the ring reads the calls of the trait Base, and Laws says what these compute. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open seed_engine (Abort)
open Refine.Mldsa (Gives)

/-! ## Words and lanes -/
/-- The type of a word, the lanes in it, and the words of a block in a product with a matrix. -/
def wordOf : Ring → UScalarTy | .Bit => .U64 | .Small => .U32 | .Wide => .U64 | .Q => .U32 | .Huge => .U128
def per : Ring → ℕ | .Bit => 64 | _ => 1
def blockOf : Ring → ℕ | .Bit => 8 | .Small => 32 | .Wide => 8 | .Q => 16 | .Huge => 4
/-- The words of a plane with count lanes. -/
def wordsFor (ρ : Ring) (count : ℕ) : ℕ := (count + per ρ - 1) / per ρ
section
variable (ρ : Ring) {ty : UScalarTy}
/-- Lane i of some words, or zero past their end. -/
def lane (l : List (UScalar ty)) (i : ℕ) : ℕ :=
  match ρ with | .Bit => (((nats l).getD (i / 64) 0).testBit (i % 64)).toNat | _ => (nats l).getD i 0
/-- The same in the ring of values. -/
def see (l : List (UScalar ty)) (i : ℕ) : ZMod (size ρ) := lane ρ l i
/-- All lanes lie under the size. This says something for residues alone. -/
def Reduced (l : List (UScalar ty)) : Prop := ∀ i, lane ρ l i < size ρ
/-- The words r have the length of l, and their lanes are f. -/
def Became (l r : List (UScalar ty)) (f : ℕ → ZMod (size ρ)) : Prop :=
  r.length = l.length ∧ Reduced ρ r ∧ ∀ i < per ρ * l.length, see ρ r i = f i
/-- The words are a plane of count lanes with the values f, and zeros after them. -/
structure Plane (count : ℕ) (l : List (UScalar ty)) (f : ℕ → ℤ) : Prop where
  length : l.length = wordsFor ρ count
  reduced : Reduced ρ l
  inside : ∀ i < count, see ρ l i = f i
  outside : ∀ i, count ≤ i → lane ρ l i = 0
/-- The planes x hold the values g, with sizes under caps. -/
structure Holds {Self : Type} (x : base.Planes Self (UScalar ty)) (g : Grid) : Prop where
  planes : x.planes.val = g.planes
  count : x.count.val = g.count
  caps : g.planes < 2 ^ 16 ∧ g.count < 2 ^ 44
  length : x.data.val.length = g.planes * wordsFor ρ g.count
  plane : ∀ c < g.planes, Plane ρ g.count ((x.data.val.drop (c * wordsFor ρ g.count)).take (wordsFor ρ g.count)) (g.val c)
end
/-- Points in any ring. -/
def IsData : base.Data → Vector → Prop
  | .None, none => True
  | .Bit x, some (.Bit, g) => Holds .Bit x g
  | .Small x, some (.Small, g) => Holds .Small x g
  | .Wide x, some (.Wide, g) => Holds .Wide x g
  | .Q x, some (.Q, g) => Holds .Q x g
  | .Huge x, some (.Huge, g) => Holds .Huge x g
  | _, _ => False
def AreData (l : List base.Data) (v : List Vector) : Prop := List.Forall₂ IsData l v

/-! ## Scalars, elements and matrices -/
/-- A scalar of 64 bits. Modulo 2^128 it keeps its sign. -/
def scalar (ρ : Ring) (a : U64) : ℤ := match ρ with | .Huge => if a.val < 2 ^ 63 then a.val else (a.val : ℤ) - 2 ^ 64 | _ => a.val
def Good (ρ : Ring) (a : U64) : Prop := match ρ with | .Bit => a.val ≤ 1 | .Q => a.val < q | _ => True
def IsScalar (ρ : Ring) (a : U64) (x : ℤ) : Prop := Good ρ a ∧ (scalar ρ a : ZMod (pub ρ)) = x
def IsRow (ρ : Ring) (a : List U64) (f : ℕ → ℤ) : Prop := ∀ c (h : c < a.length), IsScalar ρ a[c] (f c)
abbrev Element := Array U64 8#usize
def IsElem (ρ : Ring) (a : Element) (y : Pt ρ) : Prop := IsRow ρ a.val (coord ρ y)
def AreElems (ρ : Ring) (a : List Element) (y : List (Pt ρ)) : Prop := List.Forall₂ (IsElem ρ) a y
/-- What the digits from 64 on add. -/
def above (ρ : Ring) (h : ℕ) : ℤ := match ρ with | .Huge => 2 ^ 64 * h | _ => 0
structure IsMat (ρ : Ring) (m : base.Matrix) (M : Mat) : Prop where
  rows : m.rows.val = M.rows
  cols : m.cols.val = M.cols
  caps : M.rows < 2 ^ 16 ∧ M.cols < 2 ^ 16
  length : m.at.val.length = M.rows * M.cols
  high : m.high.val = [] ∨ m.high.val.length = M.rows * M.cols
  good : ∀ a ∈ m.at.val, Good ρ a
  val : ∀ r < M.rows, ∀ c < M.cols, ((scalar ρ m.at.val[r * M.cols + c]! + above ρ ((nats m.high.val).getD (r * M.cols + c) 0) : ℤ) :
    ZMod (pub ρ)) = M.val r c
/-- An element modulo 2^128. -/
def IsBig (a : Array U128 8#usize) (y : Pt .Huge) : Prop := ∀ c < 8, ((nats a.val).getD c 0 : ℤ) = coord .Huge y c

/-! ## Texts and streams -/
/-- The text has taken the bits l. -/
structure Wrote (t : text.Text) (l : Bits) : Prop where
  len : t.len.val = l.length
  room : l.length ≤ 64 * t.words.val.length
  value : wide t.words.val = ofBits l
/-- The bits l are left to read. -/
structure Reads (t : text.Text) (l : Bits) : Prop where
  cap : t.len.val < 2 ^ 60 ∧ t.at.val ≤ t.len.val
  room : t.len.val / 64 + 2 ≤ t.words.val.length
  clean : wide t.words.val < 2 ^ t.len.val
  rest : l = (toBits t.len.val (wide t.words.val)).drop t.at.val
def From (st : mldsa.keccak.Stream) (s : Source) : Prop := Gives st s.1 s.2
/-- The widths in which a ring is drawn and written. -/
def Width (ρ : Ring) (bits : ℕ) : Prop := match ρ with
  | .Small => 1 ≤ bits ∧ bits ≤ 32 | .Wide => 1 ≤ bits ∧ bits ≤ 64 | ρ => bits = bitsOf ρ
/-- A result and a state against a value, if no stream runs dry. -/
def Follows {α β : Type} (rel : α → β → Prop) (r : Result (core.result.Result α Abort)) (x : Try β) : Prop :=
  ∀ y, x.run = some y → r ⦃ o => Matches rel o y ⦄

/-! ## The trait Base -/
/-- **What the calls of Base compute in the ring ρ.** -/
class Laws {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) (ρ : outParam Ring) : Prop where
  words64 : Words64
  kind : ty = wordOf ρ
  ring : B.RING = .ok ρ
  block : B.BLOCK ⦃ r => r.val = blockOf ρ ⦄
  zero : B.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default ⦃ r => r.val = 0 ⦄
  clone : ∀ x, B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = .ok x
  words : ∀ count, B.words count ⦃ r => r.val = wordsFor ρ count.val ⦄
  add : ρ ≠ .Huge → ∀ a b x y, IsScalar ρ a x → IsScalar ρ b y → B.add a b ⦃ r => IsScalar ρ r (x + y) ⦄
  neg : ρ ≠ .Huge → ∀ a x, IsScalar ρ a x → B.neg a ⦃ r => IsScalar ρ r (-x) ⦄
  mul : ρ ≠ .Huge → ∀ a b x y, IsScalar ρ a x → IsScalar ρ b y → B.mul a b ⦃ r => IsScalar ρ r (x * y) ⦄
  unit : ρ ≠ .Huge → ∀ a x, IsScalar ρ a x → B.unit a ⦃ r => (r = true ↔ IsUnit (x : ZMod (pub ρ))) ⦄
  inverse : ρ ≠ .Huge → ∀ a x, IsScalar ρ a x → B.inverse a ⦃ r => ∃ y, IsScalar ρ r y ∧
    (ρ = .Q ∨ IsUnit (x : ZMod (pub ρ)) → (y : ZMod (pub ρ)) = Ring.inverse (x : ZMod (pub ρ))) ⦄
  of : ∀ a, (ρ = .Q → a.val < q) → B.of a ⦃ r => IsScalar ρ r (scalar ρ a) ⦄
  minus : B.neg 1#u64 ⦃ r => IsScalar ρ r (-1) ⦄
  huge : ρ = .Huge → ∀ a b, B.add a b = .ok (a.wrapping_add b) ∧ B.neg a = .ok (UScalar.wrapping_sub 0#u64 a) ∧
    B.mul a b = .ok (a.wrapping_mul b)
  add_scaled : ∀ (out x : Slice (UScalar ty)) a s, out.val.length ≤ x.val.length → Reduced ρ out.val → Reduced ρ x.val → IsScalar ρ a s →
    B.add_scaled out x a ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + s * see ρ x.val i ⦄
  add_product : ∀ out x y : Slice (UScalar ty), out.val.length ≤ x.val.length → out.val.length ≤ y.val.length → Reduced ρ out.val →
    Reduced ρ x.val → Reduced ρ y.val → B.add_product out x y ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i + see ρ x.val i * see ρ y.val i ⦄
  add_rows : ∀ (out x : Slice (UScalar ty)) (a b : Slice U64) f g cols, cols < 2 ^ 17 → out.val.length = 2 * blockOf ρ →
    x.val.length = cols * blockOf ρ → a.val.length = cols → b.val.length = cols → Reduced ρ out.val → Reduced ρ x.val → IsRow ρ a.val f →
    IsRow ρ b.val g → let n := per ρ * blockOf ρ
    B.add_rows out (a, b) x ⦃ r => Became ρ out.val r.val fun i =>
      see ρ out.val i + ∑ c ∈ range cols, ((if i < n then f c else g c : ℤ) : ZMod (size ρ)) * see ρ x.val (c * n + i % n) ⦄
  add_high : ∀ (out x : Slice (UScalar ty)) (a b : Slice U64) cols, cols < 2 ^ 17 → out.val.length = 2 * blockOf ρ →
    x.val.length = cols * blockOf ρ → a.val.length = cols → b.val.length = cols → Reduced ρ out.val → let n := per ρ * blockOf ρ
    B.add_high out (a, b) x ⦃ r => Became ρ out.val r.val fun i => see ρ out.val i +
      ∑ c ∈ range cols, (above ρ ((nats (if i < n then a.val else b.val)).getD c 0) : ZMod (size ρ)) * see ρ x.val (c * n + i % n) ⦄
  high : ∀ (x : Slice (UScalar ty)) (i : Usize), i.val < per ρ * x.val.length → B.high x i ⦃ r => r.val = lane ρ x.val i.val / 2 ^ 64 ⦄
  put_high : ∀ (x : Slice (UScalar ty)) (i : Usize) (v : U64), i.val < per ρ * x.val.length → Reduced ρ x.val →
    B.put_high x i v ⦃ r => Became ρ x.val r.val fun j => see ρ x.val j + if j = i.val then (above ρ v.val : ZMod (size ρ)) else 0 ⦄
  fill : ∀ (out : Slice (UScalar ty)) (count : Usize) v s, out.val.length = wordsFor ρ count.val → IsScalar ρ v s →
    B.fill out count v ⦃ r => Plane ρ count.val r.val fun _ => s ⦄
  add_lanes : ∀ (out x : Slice (UScalar ty)) (a b len : Usize), a.val + len.val ≤ per ρ * out.val.length →
    b.val + len.val ≤ per ρ * x.val.length → a.val + len.val < 2 ^ 63 → b.val + len.val < 2 ^ 63 → Reduced ρ out.val → Reduced ρ x.val →
    B.add_lanes out a x b len ⦃ r => Became ρ out.val r.val fun i =>
      see ρ out.val i + if a.val ≤ i ∧ i < a.val + len.val then see ρ x.val (b.val + (i - a.val)) else 0 ⦄
  word : ρ = .Bit → ∀ (x : Slice (UScalar ty)) (i : Usize), i.val < x.val.length → B.word x i ⦃ r => r.val = (nats x.val).getD i.val 0 ⦄
  add_bits : ρ = .Bit → ∀ (out : Slice (UScalar ty)) (x : Slice U64) (a b len : Usize), a.val + len.val ≤ 64 * out.val.length →
    b.val + len.val ≤ 64 * x.val.length → a.val + len.val < 2 ^ 63 → b.val + len.val < 2 ^ 63 →
    B.add_bits out a x b len ⦃ r => Became ρ out.val r.val fun i =>
      see ρ out.val i + if a.val ≤ i ∧ i < a.val + len.val then (lane .Bit x.val (b.val + (i - a.val)) : ZMod (size ρ)) else 0 ⦄
  get : ∀ (x : Slice (UScalar ty)) (i : Usize), i.val < per ρ * x.val.length → B.get x i ⦃ r => r.val = lane ρ x.val i.val % 2 ^ 64 ⦄
  put : ∀ (x : Slice (UScalar ty)) (i : Usize) (v : U64), i.val < per ρ * x.val.length →
    B.put x i v ⦃ r => r.val.length = x.val.length ∧ (Reduced ρ x.val → (ρ = .Q → v.val < q) →
      Became ρ x.val r.val fun j => see ρ x.val j + if j = i.val then (v.val : ZMod (size ρ)) else 0) ⦄
  draw : ∀ st s (out : Slice (UScalar ty)) (count bits : Usize) v s', From st s → Width ρ bits.val → count.val < 2 ^ 56 →
    out.val.length = wordsFor ρ count.val → drawPlane ρ bits.val count.val s = some (v, s') →
    B.draw st out count bits ⦃ st' r => From st' s' ∧ Plane ρ count.val r.val fun i => (v.getD i 0 : ℕ) ⦄
  encode : ∀ (out : alloc.vec.Vec U8) (x : Slice (UScalar ty)) (count bits : Usize), Width ρ bits.val → count.val < 2 ^ 52 →
    out.val.length < 2 ^ 60 → count.val ≤ per ρ * x.val.length → Reduced ρ x.val → B.encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack bits.val ((List.range count.val).map fun i => lane ρ x.val i % 2 ^ bits.val) ⦄
  decode : ∀ (b : Slice U8) (out : Slice (UScalar ty)) (count bits : Usize), Width ρ bits.val → count.val < 2 ^ 52 →
    out.val.length = wordsFor ρ count.val → B.decode b out count bits ⦃ r out' => out'.val.length = out.val.length ∧
      Matches (fun _ v => Plane ρ count.val out'.val fun i => (v.getD i 0 : ℕ)) r (orElse .Malformed (planeOf ρ bits.val count.val (bytes b.val))) ⦄

/-- **The way between Data and planes.** -/
class HeldLaws {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) (ρ : outParam Ring) : Prop extends Laws H.BaseInst ρ where
  hold : ∀ x, H.hold x ⦃ d => H.view d = .ok (some x) ∧ ∀ g, IsData d (some (ρ, g)) ↔ Holds ρ x g ⦄
  view : ∀ d, H.view d ⦃ o => match o with
    | some x => H.hold x = .ok d ∧ ∀ v, IsData d v ↔ ∃ g, v = some (ρ, g) ∧ Holds ρ x g
    | none => ∀ g, ¬ IsData d (some (ρ, g)) ⦄

/-- The five rings. -/
abbrev onBit := base.Bit.Insts.Large_engineBaseHeldU64
abbrev onSmall := base.Small.Insts.Large_engineBaseHeldU32
abbrev onWide := base.Wide.Insts.Large_engineBaseHeldU64
abbrev onQ := base.Q.Insts.Large_engineBaseHeldU32
abbrev onHuge := base.Huge.Insts.Large_engineBaseHeldU128
/-- **All five rings meet the laws.** -/
def Lawful : Prop := Words64 → HeldLaws onBit .Bit ∧ HeldLaws onSmall .Small ∧ HeldLaws onWide .Wide ∧ HeldLaws onQ .Q ∧ HeldLaws onHuge .Huge

/-- **The readings lose nothing.** Values fix all words of points and of elements, and the low words of a matrix. -/
def Faithful : Prop := (∀ d d' v, IsData d v → IsData d' v → d = d') ∧
  (∀ ρ a b y, IsElem ρ a y → IsElem ρ b y → a = b) ∧ ∀ ρ m m' M, IsMat ρ m M → IsMat ρ m' M → m.at = m'.at

end Refine.LargeEngine
