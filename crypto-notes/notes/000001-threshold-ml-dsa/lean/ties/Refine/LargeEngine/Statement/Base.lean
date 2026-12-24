import Refine.LargeEngine.Statement.Readings
/-! # The calls on rings, planes, matrices, points and texts

The files base.rs, points.rs, huge.rs and text.rs. A claim on generic code holds for each instance B of Base that meets the laws of a ring. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)

/-- A claim for each ring and each instance that meets its laws. -/
def Each (P : {Self : Type} → {ty : UScalarTy} → base.Base Self (UScalar ty) → Ring → Prop) : Prop :=
  ∀ {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) (ρ : Ring) [Laws B ρ], P B ρ

/-- **The numbers of a ring.** With the feature lab off, no rule is left out. -/
def Numbers : Prop := Words64 → (∀ ρ : Ring, base.Ring.bits ρ ⦃ r => r.val = bitsOf ρ ⦄ ∧ base.Ring.planes ρ ⦃ r => r.val = coords ρ ⦄ ∧
    base.Ring.lanes ρ ⦃ r => r.val = lanes ρ ⦄ ∧ base.Ring.degree ρ ⦃ r => r.val = degreeOf ρ ⦄ ∧
    base.Ring.wider ρ = .ok (match ρ with | .Small => some .Wide | .Wide => some .Huge | _ => none)) ∧
  base.RINGS.val = [.Bit, .Small, .Wide, .Q] ∧
  (∀ planes count bits : Usize, planes.val < 2 ^ 16 → count.val < 2 ^ 40 → bits.val < 2 ^ 7 →
    base.Ring.bytes planes count bits ⦃ r => r.val = planes.val * ((count.val * bits.val + 7) / 8) ⦄) ∧
  (∀ bits : Usize, 1 ≤ bits.val → bits.val ≤ 64 → base.mask bits ⦃ r => r.val = 2 ^ bits.val - 1 ⦄) ∧
  (∀ a : U64, base.odd_inverse a ⦃ r => Odd a.val → a.val * r.val % 2 ^ 64 = 1 ⦄) ∧ ∀ a b : U64, rule.off a b = .ok false

/-- **Planes.** A plane that is lent and given back replaces the old one. -/
def OnPlanes : Prop := Each fun B ρ => (∀ planes count : Usize, planes.val < 2 ^ 16 → count.val < 2 ^ 44 →
    Planes.new B planes count ⦃ r => Holds ρ r (.zero planes.val count.val) ⦄) ∧
  (∀ (b : Slice U8) (planes count bits : Usize), planes.val < 2 ^ 16 → count.val < 2 ^ 40 → Width ρ bits.val →
    Planes.decode B b planes count bits ⦃ r => Matches (Holds ρ) r (orElse .Malformed (gridOf ρ bits.val planes.val count.val (bytes b.val))) ⦄) ∧
  ∀ x g, Holds ρ x g → Planes.words B x ⦃ r => r.val = wordsFor ρ g.count ⦄ ∧
    (∀ c : Usize, c.val < g.planes → Planes.plane B x c ⦃ r => Plane ρ g.count r.val (g.val c.val) ⦄ ∧
      Planes.plane_mut B x c ⦃ r back => Plane ρ g.count r.val (g.val c.val) ∧
        ∀ y f, Plane ρ g.count y.val f → Holds ρ (back y) (g.setPlane c.val f) ⦄) ∧
    (∀ a len : Usize, a.val + len.val ≤ g.planes → Planes.rows B x a len ⦃ r => Holds ρ r (g.rows a.val len.val) ⦄) ∧
    (∀ a len : Usize, a.val + len.val ≤ g.count → Planes.part B x a len ⦃ r => Holds ρ r (g.part a.val len.val) ⦄) ∧
    (∀ (out : alloc.vec.Vec U8) (bits : Usize), Width ρ bits.val → g.count < 2 ^ 40 → out.val.length < 2 ^ 59 → g.planes * g.count < 2 ^ 52 →
      Planes.encode B x out bits ⦃ r => bytes r.val = bytes out.val ++ g.bytes ρ bits.val ⦄) ∧
    ∀ y h, Holds ρ y h → (∀ a s, h.count = g.count → g.planes ≤ h.planes → IsScalar ρ a s →
        Planes.add_scaled B x y a ⦃ r => Holds ρ r (g.addScaled h s) ⦄) ∧
      ∀ a : Usize, g.planes ≤ h.planes → a.val + h.count ≤ g.count → Planes.add_at B x a y ⦃ r => Holds ρ r (g.addAt a.val h) ⦄

/-- **Matrices.** The inverse is that modulo the public modulus, for entries in a ring in which places compute. -/
def OnMatrices : Prop := Each fun B ρ => (∀ rows cols : Usize, rows.val < 2 ^ 16 → cols.val < 2 ^ 16 →
    base.Matrix.new rows cols ⦃ r => IsMat ρ r (.zero rows.val cols.val) ∧ r.high.val = [] ⦄) ∧
  ∀ m M, IsMat ρ m M → (∀ i : Usize, i.val < M.rows → base.Matrix.row m i ⦃ r => r.val = (m.at.val.drop (i.val * M.cols)).take M.cols ⦄) ∧
    (∀ rows : Usize, rows.val ≤ M.rows → base.Matrix.keep m rows ⦃ r => IsMat ρ r (M.keep rows.val) ∧ (m.high.val = [] → r.high.val = []) ⦄) ∧
    (∀ x g, Holds ρ x g → g.planes = M.cols → base.Matrix.times B m x ⦃ r => Holds ρ r (M.times g) ⦄ ∧
      ∀ y h, Holds ρ y h → h.planes = M.rows → h.count = g.count → base.Matrix.apply B m x y ⦃ r => Holds ρ r (M.apply g h) ⦄) ∧
    (ρ ≠ .Huge → M.cols = M.rows → base.Matrix.inverse B m ⦃ r => match r with
      | some r => IsUnit (M.modulo (pub ρ)) ∧ IsMat ρ r (M.inverse (pub ρ)) ∧ r.high.val = []
      | none => ¬ IsUnit (M.modulo (pub ρ)) ⦄)

/-- The terms of a whole list. -/
def IsList (t : Terms) (n f slots : ℕ) : Prop := t.n.val = n ∧ t.f.val = f ∧ t.slots.val = slots ∧ Whole t
/-- The members rise and lie in the list. -/
def Rising (n : ℕ) (m : List ℕ) : Prop := m.Pairwise (· < ·) ∧ ∀ j ∈ m, j < n
/-- **Terms.** among gives the part on these members, or terms that are not valid. -/
def OnTerms : Prop := Words64 → (∀ n f slots : Usize, Terms.new n f slots ⦃ r => IsList r n.val f.val slots.val ⦄ ∧
    (n.val < 2 ^ 63 → f.val < 2 ^ 63 → Terms.most n f ⦃ r => IsList r n.val f.val (min ((n.val + 1 - 2 * f.val) / 2) (256 - n.val)) ⦄)) ∧
  ∀ t : Terms, Terms.whole t ⦃ r => (r = true ↔ Whole t) ⦄ ∧ (t.base.val < 2 ^ 63 → Terms.valid t ⦃ r => (r = true ↔ Valid t) ⦄) ∧
    Terms.encode t ⦃ r => bytes r.val = termBytes t ⦄ ∧ (Valid t → Terms.degree t ⦃ r => r.val = deg t ⦄ ∧
      ∀ ρ, Terms.values t ρ ⦃ r => r.val = t.slots.val * lanes ρ ⦄) ∧
    (∀ a b : Usize, Terms.number t a ⦃ r => r.val = numberAt t a.val ⦄ ∧ Terms.ends t a b ⦃ r => bytes r.val = ends t a.val b.val ⦄) ∧
    (∀ t', points.Terms.Insts.CoreCmpPartialEqTerms.eq t t' ⦃ r => (r = true ↔ t = t') ⦄) ∧
    ∀ (m : Slice Usize) (slots : Usize), Terms.among t m slots ⦃ r => r.base = t.base ∧ r.n.val = m.val.length ∧
      r.slots = slots ∧ if Whole t ∧ Valid t ∧ Rising t.n.val (nats m.val) then r.f = t.f ∧
        ∀ j < 256, numberAt r j = if m.val.length = t.n.val ∧ slots = t.slots then j else (nats m.val).getD j 0 else r.f.val = 0 ⦄

/-- The tables in and out, lane by lane. -/
def laneIn (ρ : Ring) (b : ℕ) : Pt ρ := match ρ with | .Q => 1 | ρ => elem ρ fun c => ((nats (points.IN.val[b]!).val).getD c 0 : ℕ)
def laneOut (ρ : Ring) (b c : ℕ) : ℤ := match ρ with | .Q => if c = 0 then 1 else 0 | _ => ((nats (points.OUT.val[b]!).val).getD c 0 : ℕ)
/-- out_b(y). -/
def outAt (ρ : Ring) (b : ℕ) (y : Pt ρ) : ℤ := ∑ c ∈ range (coords ρ), laneOut ρ b c * coord ρ y c
/-- The points that planes of the powers of z up to 2 w - 2 stand for. -/
def lower (ρ : Ring) (g : Grid) : Grid := .ofPoints ρ g.count fun i => ∑ k ∈ range (2 * coords ρ - 1), (g.val k i : Pt ρ) * zed ρ ^ k
/-- **Elements, weights and products of points.** Modulo 2^128 only constants, digits, slots, points, map and lower compute. -/
def OnPoints : Prop := Each fun B ρ =>
  (∀ a x, IsScalar ρ a x → points.constant a ⦃ r => IsElem ρ r x ⦄) ∧
  (ρ ≠ .Q → ∀ a : Usize, a.val < 256 → points.digits a ⦃ r => IsElem ρ r (digits (zed ρ) a.val) ⦄) ∧
  (∀ (t : Terms) (j : Usize), (j.val < 256 → Terms.slot B t j ⦃ r => IsElem ρ r (slotAt ρ j.val) ⦄) ∧
    (t.base.val + numberAt t j.val < 256 → Terms.point B t j ⦃ r => IsElem ρ r (pointAt t ρ j.val) ⦄)) ∧
  (∀ (nodes targets : Slice Element) x y, AreElems ρ nodes.val x → AreElems ρ targets.val y → 1 ≤ x.length → x.length ≤ 512 → y.length ≤ 512 →
    points.map B nodes targets ⦃ r => IsMat ρ r (interp ρ x y) ⦄) ∧
  (∀ x g, Holds ρ x g → g.planes = 2 * coords ρ - 1 → points.lower B x ⦃ r => Holds ρ r (lower ρ g) ⦄) ∧
  (ρ ≠ .Huge → (∀ a b x y, IsElem ρ a x → IsElem ρ b y → points.sub B a b ⦃ r => IsElem ρ r (x - y) ⦄ ∧
      points.mul B a b ⦃ r => IsElem ρ r (x * y) ⦄ ∧ points.inverse B a ⦃ r => IsElem ρ r (Ring.inverse x) ⦄) ∧
    (∀ a : Element, (∀ c ∈ a.val, Good ρ c) → points.double B a ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧
      ∀ x, ρ ≠ .Q → IsElem ρ a x → IsElem ρ r (zed ρ * x) ⦄) ∧
    points.traces B ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧ ∀ k (h : k < r.val.length), (ρ = .Q → k = 0) → IsScalar ρ r.val[k] (traceAt ρ k 1) ⦄ ∧
    (∀ b : Usize, b.val < 4 → points.lane_in B b ⦃ r => IsElem ρ r (laneIn ρ b.val) ⦄ ∧
      points.lane_out B b ⦃ r => IsRow ρ r.val (laneOut ρ b.val) ⦄) ∧
    (∀ (nodes targets : Slice Element) x y, AreElems ρ nodes.val x → AreElems ρ targets.val y → x.length ≤ 512 → y.length ≤ 512 →
      points.lagrange B nodes targets ⦃ r => AreElems ρ r.val (weightTable x y) ⦄) ∧
    (∀ (a : Slice Element) (cols : Usize) y, AreElems ρ a.val y → 1 ≤ cols.val → cols.val ≤ 512 → cols.val ∣ y.length → y.length / cols.val ≤ 4096 →
      points.expand B a cols ⦃ r => IsMat ρ r (expand ρ y cols.val) ∧ r.high.val = [] ⦄) ∧
    ∀ out x y g g₁ g₂, Holds ρ out g → Holds ρ x g₁ → Holds ρ y g₂ → g.planes = coords ρ → g₁.planes = coords ρ → g₂.planes = coords ρ →
      g₁.count = g.count → g₂.count = g.count → points.add_product B out x y ⦃ r =>
        Holds ρ r (g.addScaled (.ofPoints ρ g.count fun i => g₁.point ρ 0 i * g₂.point ρ 0 i) 1) ⦄)

/-- The matrix whose column i is the element with Tr(z^i y) = 1 and the other seven such traces zero. -/
def duals : Mat := Mat.inverse ⟨8, 8, fun r c => traceAt .Huge (r + c) 1⟩ (2 ^ 128)
/-- A list of words as a matrix. -/
def matOf (l : List ℕ) (rows cols : ℕ) : Mat := ⟨rows, cols, fun r c => (l.getD (r * cols + c) 0 : ℕ)⟩
/-- **Elements and matrices modulo 2^128.** -/
def OnHuge : Prop := Words64 → (∀ a y, IsElem .Huge a y → huge.big a ⦃ r => IsBig r y ⦄) ∧
  (∀ a b x y, IsBig a x → IsBig b y → huge.mul a b ⦃ r => IsBig r (x * y) ⦄) ∧
  (∀ (nodes targets : Slice Element) x y, AreElems .Huge nodes.val x → AreElems .Huge targets.val y → x.length ≤ 512 → y.length ≤ 512 →
    huge.lagrange nodes targets ⦃ r => List.Forall₂ IsBig r.val (weightTable x y) ⦄) ∧
  (∀ (a : Slice U128) (cols : Usize) rows, a.val.length = rows * cols.val → rows < 2 ^ 16 → cols.val < 2 ^ 16 → huge.matrix a cols ⦃ r =>
    let M := matOf (nats a.val) (if cols.val = 0 then 0 else rows) cols.val; IsMat .Huge r M ∧ IsMat .Wide r M ⦄) ∧
  (∀ (a : Slice (Array U128 8#usize)) (cols : Usize) y, List.Forall₂ IsBig a.val y → 1 ≤ cols.val → cols.val ≤ 512 → cols.val ∣ y.length →
    y.length / cols.val ≤ 4096 → huge.expand a cols ⦃ r => IsMat .Huge r (expand .Huge y cols.val) ⦄) ∧
  (∀ (a : Slice U128) (n : Usize), n.val < 2 ^ 16 → a.val.length = n.val * n.val → huge.invert a n ⦃ r => r.val.length = n.val * n.val ∧
    let M := matOf (nats a.val) n.val n.val
    (IsUnit (M.modulo (2 ^ 128)) → ∀ i < n.val, ∀ k < n.val, (matOf (nats r.val) n.val n.val).val i k = (M.inverse (2 ^ 128)).val i k) ⦄) ∧
  huge.duals ⦃ r => IsMat .Huge r duals ∧ IsMat .Wide r duals ⦄

/-- **Texts.** A reader returns on all bytes under the cap, and a refusal leaves a text that can be read on. -/
def OnTexts : Prop := Each fun B ρ => text.Text.Insts.CoreDefaultDefault.default ⦃ r => Wrote r [] ⦄ ∧
  (∀ t l, Wrote t l → l.length < 2 ^ 60 → (∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 60 →
      Text.end t out ⦃ r => bytes r.val = bytes out.val ++ textBytes l ⦄) ∧ ∀ bits : Usize, Width ρ bits.val →
    (∀ (x : Slice _) (count : Usize), count.val < 2 ^ 52 → count.val ≤ per ρ * x.val.length → Text.put B t x count bits ⦃ r =>
      Wrote r (l ++ (List.range count.val).flatMap fun i => toBits bits.val (lane ρ x.val i)) ⦄) ∧
    ∀ x g, Holds ρ x g → g.planes * g.count < 2 ^ 52 → Text.put_all B t x bits ⦃ r => Wrote r (l ++ g.text ρ bits.val) ⦄) ∧
  (∀ b : Slice U8, b.val.length < 2 ^ 56 → Text.of b ⦃ r => Reads r (textOf (bytes b.val)) ⦄) ∧
  ∀ t l, Reads t l → Text.done t ⦃ r => r = if Spent l then .Ok () else .Err .Malformed ⦄ ∧ ∀ count bits : Usize, Width ρ bits.val →
    (∀ (out : Slice _) (a : Usize), count.val < 2 ^ 52 → a.val + count.val ≤ per ρ * out.val.length → a.val < 2 ^ 62 → Reduced ρ out.val →
      Text.take B t out a count bits ⦃ r t' out' => out'.val.length = out.val.length ∧ match takeValues ρ bits.val count.val l with
        | .ok y => r = .Ok () ∧ Reads t' y.2 ∧ Became ρ out.val out'.val fun i =>
            see ρ out.val i + if a.val ≤ i ∧ i < a.val + count.val then ((y.1.getD (i - a.val) 0 : ℕ) : ZMod (size ρ)) else 0
        | .error e => r = .Err e ∧ ∃ l', Reads t' l' ⦄) ∧
    ∀ planes : Usize, planes.val < 2 ^ 16 → count.val < 2 ^ 44 → Text.take_all B t planes count bits ⦃ r t' =>
      Matches (fun x y => Holds ρ x y.1 ∧ Reads t' y.2) r (takeGrid ρ bits.val planes.val count.val l) ∧ ∃ l', Reads t' l' ⦄

/-- **Lanes multiply, and matrices of points act on points.** -/
def Laned : Prop := ∀ ρ : Ring, ρ ≠ .Huge → (∑ b ∈ range (lanes ρ), laneIn ρ b = 1) ∧
  (∀ a < lanes ρ, ∀ b < lanes ρ, ∀ c < lanes ρ, (outAt ρ c (laneIn ρ a * laneIn ρ b) : ZMod (pub ρ)) = if a = b ∧ b = c then 1 else 0) ∧
  ∀ (y : List (Pt ρ)) cols (g : Grid) r i, ((expand ρ y cols).times g).point ρ r i = ∑ k ∈ range cols, y.getD (r * cols + k) 0 * g.point ρ k i
/-- **The trace form is perfect,** so that duals is an inverse, and matrices of points act on points modulo 2^128 too. -/
def Traced : Prop := (∀ ρ : Ring, ρ ≠ .Q → IsUnit (traceAt ρ 5 1 : ZMod (pub ρ)) ∧
    IsUnit (Mat.modulo ⟨8, 8, fun r c => traceAt ρ (r + c) 1⟩ (pub ρ))) ∧
  ∀ (y : List (Pt .Huge)) cols (g : Grid) r i,
    ((expand .Huge y cols).times g).point .Huge r i = ∑ k ∈ range cols, y.getD (r * cols + k) 0 * g.point .Huge k i

/-- **Calls on values that are not yet tested, and copies.** -/
def Copies : Prop := (Each fun B ρ => (∀ (x : Planes _ _) (c : Usize), let w := wordsFor ρ x.count.val
      x.data.val.length = x.planes.val * w → c.val < x.planes.val → Planes.plane B x c ⦃ r => r.val = (x.data.val.drop (c.val * w)).take w ⦄) ∧
    (∀ (t : Terms) σ, t.slots.val < 2 ^ 61 → Terms.values t σ ⦃ r => r.val = t.slots.val * lanes σ ⦄) ∧
    points.digits 1#usize ⦃ r => IsElem ρ r 1 ⦄ ∧
    (ρ ≠ .Huge → ∀ (nodes targets : Slice Element) x y, AreElems ρ nodes.val x → AreElems ρ targets.val y → 1 ≤ x.length → x.length ≤ 512 →
      y.length ≤ 512 → points.map B nodes targets ⦃ r => r.high.val = [] ⦄) ∧
    ∀ x, base.Planes.Insts.CoreCloneClone.clone B.coremarkerCopyInst.cloneInst B B.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst x = .ok x) ∧
  (∀ m, base.Matrix.Insts.CoreCloneClone.clone m = .ok m) ∧ (∀ d, base.Data.Insts.CoreCloneClone.clone d = .ok d) ∧
  ∀ {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) (ρ : Ring) [HeldLaws H ρ] d g, IsData d (some (ρ, g)) →
    base.seen H d ⦃ x => Holds ρ x g ⦄

/-- The terms with the most slots for 25 and for 100 holders are valid, and terms of whole lists exist. -/
def TermsMet : Prop := ∀ t : Terms, IsList t 25 8 5 ∨ IsList t 100 33 17 → Valid t
def TermsExist : Prop := Words64 → ∀ n f slots : Usize, ∃ t, IsList t n.val f.val slots.val

end Refine.LargeEngine
