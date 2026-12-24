import Refine.SeedEngine.Statement.Dot
/-! # Points and terms of places with dots, and modulo p

Step 2 of Algorithm 2 under section 10 of specs/seed-engine.md. The lanes of wire a are x a. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

section Lanes
variable {R : Type} [CommRing R] (x : ℕ → List R) (t : Step)
/-- Lane i of a form. -/
def formLane (f : Form) (i : ℕ) : R :=
  f.linear.elim 0 (fun a => (x a.val).getD i 0) + (f.products.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum
/-- The lanes of the dot of a place, if it has one. -/
def dotOf : List R := t.dot.elim [] fun d =>
  dotLanes d (x d.left.wire.val) (t.inner.elim (x d.right.wire.val) fun e => dotLanes e (x e.left.wire.val) (x e.right.wire.val))
/-- The points of a place: its form and its dot. -/
def placeLanes (f : Form) : List R := (List.range t.count.val).map fun i => formLane x f i + (dotOf x t).getD i 0
/-- The points y less the mask, times L. -/
def termLanes (L : R) (y : List R) : List R :=
  (List.range t.count.val).map fun i => L * (y.getD i 0 - t.mask.elim 0 fun a => (x a.val).getD i 0)
/-- The mask is held. H a says that the store holds the lanes of wire a. -/
def MaskHeld (H : Wire → Prop) : Prop := t.count.val < cap ∧ ∀ a ∈ t.mask, H a ∧ (x a.val).length = t.count.val
/-- All other wires that the place reads are held, and its dot fits. -/
def FormHeld (H : Wire → Prop) (f : Form) : Prop := t.form = some f ∧
  (∀ a : Wire, a.val ∈ formWires f → H a ∧ (x a.val).length = t.count.val) ∧
  ∀ d ∈ t.dot, DotOk d ∧ d.rows.val * d.cols.val * d.outer.val = t.count.val ∧ H d.left.wire ∧ d.outer.val ∣ (x d.left.wire.val).length ∧
    match t.inner with
    | none => H d.right.wire ∧ d.outer.val ∣ (x d.right.wire.val).length
    | some e => DotOk e ∧ H e.left.wire ∧ H e.right.wire
end Lanes

/-- Wire w of the store holds the points x over the check ring modulo p. -/
def HasWhole (s : store.Store) (w : Wire) (x : List P26) : Prop :=
  x.length < cap ∧ ∃ l, s.points.val[w.val]? = some (.P l) ∧ RedPs l.val ∧ elsP l.val = x
/-- A part holds residues modulo p, or the coefficients of elements over them. -/
def ShortPart (r : terms.Part) (y : List Fs) : Prop := ∃ v, r = .Short v ∧ RedS v.val ∧ v.val.map resS = y
def WholePart (r : terms.Part) (y : List P26) : Prop :=
  ∃ v, r = .Short v ∧ RedS v.val ∧ v.val.length = 26 * y.length ∧ pList y.length (nats v.val) = y

/-- The term of a place on bits, with a dot or none. -/
def TermsBits : Prop := Words64 → ∀ s (t : Step) f x T panel j slot w handed, t.ring = .Bit → t.inner = none →
  let H := fun a : Wire => HasBits (degreeOf T) s a (x a.val)
  FormHeld x t H f → MaskHeld x t H → IsWeight T panel j slot w → terms.term s t handed w ⦃ r =>
    IsPart .Bit t.count.val r ((Vec.k (termLanes x t (weightE T panel j slot) (placeLanes x t f))).low (degreeOf T)) ⦄

/-- The points and the term of a place modulo p. -/
def TermsShort : Prop := Words64 → ∀ s (t : Step) f x, t.ring = .Short → let H := fun a : Wire => HasShort s a (x a.val)
  FormHeld x t H f → (terms.points_of s t ⦃ r => ∃ v, r = .Residues v ∧ RedS v.val ∧ v.val.map resS = placeLanes x t f ⦄ ∧
    ∀ handed w L, MaskHeld x t H → IsS w.short L → terms.term s t handed w ⦃ r => ShortPart r (termLanes x t L (placeLanes x t f)) ⦄)

/-- The term of a place with no dot over the check ring modulo p, from a form or from points that were handed in. -/
def TermsWhole : Prop := Words64 → ∀ s (t : Step) x w L, t.ring = .P26 → t.dot = none → let H := fun a : Wire => HasWhole s a (x a.val)
  MaskHeld x t H → IsS w.short L →
  (∀ f handed, FormHeld x t H f → terms.term s t handed w ⦃ r => WholePart r (termLanes x t (inP L) (placeLanes x t f)) ⦄) ∧
  ∀ y : alloc.vec.Vec fp.P, t.form = none → y.val.length = t.count.val → RedPs y.val →
    terms.term s t (.P y) w ⦃ r => WholePart r (termLanes x t (inP L) (elsP y.val)) ⦄

/-- The weight modulo p of a sender. -/
def WeightShort : Prop := ∀ t (panel : U32) (j s : Usize), Valid t → panel.val < 2 ^ t.n.val → j.val < t.n.val → s.val < t.slots.val →
  terms.Weight.new t panel j s ⦃ w => IsS w.short (weight pointS (-s.val) panel.val j.val) ⦄

/-- shift adds a reply to the points of a mask. -/
def ShiftsShort : Prop :=
  (∀ a b : alloc.vec.Vec U32, a.val.length = b.val.length → RedS a.val → RedS b.val → terms.shift (.Residues a) (.Residues b) .Short ⦃ r =>
    ∃ v, r = .Residues v ∧ RedS v.val ∧ v.val.map resS = List.zipWith (· + ·) (a.val.map resS) (b.val.map resS) ⦄) ∧
  ∀ a b : alloc.vec.Vec fp.P, a.val.length = b.val.length → RedPs a.val → RedPs b.val → terms.shift (.P a) (.P b) .P26 ⦃ r =>
    ∃ v, r = .P v ∧ RedPs v.val ∧ elsP v.val = List.zipWith (· + ·) (elsP a.val) (elsP b.val) ⦄

/-- join adds two parts of one length, both of bits, both modulo q or both modulo p. -/
def JoinsParts : Prop :=
  (∀ ring c a b x y, ring = .Bit ∨ ring = .Residue → IsPart ring c a x → IsPart ring c b y →
    terms.Part.join a b ⦃ r => IsPart ring c r (x.add y) ⦄) ∧
  ∀ a b x y, x.length = y.length → ShortPart a x → ShortPart b y → terms.Part.join a b ⦃ r => ShortPart r (List.zipWith (· + ·) x y) ⦄

end Refine.SeedEngine.Batch
