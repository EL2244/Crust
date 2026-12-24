import Refine.LargeEngine.Proof.Calls.Rings
import Refine.LargeEngine.Proof.Points
/-! The claims on points as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
@[step] theorem points.constant_spec [Fact Words64] {ρ : Ring} (a : U64) (x : ℤ) (h : IsScalar ρ a x) :
    points.constant a ⦃ r => IsElem ρ r x ⦄ := by
  obtain ⟨_, _, B, _⟩ := some_base ρ
  exact (onPoints_holds B ρ).1 a x h
@[step] theorem points.digits_spec [Fact Words64] (a : Usize) (h : a.val < 256) :
    points.digits a ⦃ r => ∀ ρ, ρ ≠ .Q → IsElem ρ r (digits (zed ρ) a.val) ⦄ := by
  refine spec_all (fun ρ e => ?_) .Bit (by simp)
  obtain ⟨_, _, B, _⟩ := some_base ρ
  exact (onPoints_holds B ρ).2.1 e a h
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
@[step] theorem Terms.slot_spec (t : Terms) (j : Usize) (h : j.val < 256) : Terms.slot B t j ⦃ r => IsElem ρ r (slotAt ρ j.val) ⦄ :=
  ((onPoints_holds B ρ).2.2.1 t j).1 h
@[step] theorem Terms.point_spec (t : Terms) (j : Usize) (h : t.base.val + numberAt t j.val < 256) :
    Terms.point B t j ⦃ r => IsElem ρ r (pointAt t ρ j.val) ⦄ := ((onPoints_holds B ρ).2.2.1 t j).2 h
@[step] theorem points.map_spec (nodes targets : Slice Element) (x y : List (Pt ρ)) (hx : AreElems ρ nodes.val x)
    (hy : AreElems ρ targets.val y) (h : 1 ≤ x.length) (h' : x.length ≤ 512) (h'' : y.length ≤ 512) :
    points.map B nodes targets ⦃ r => IsMat ρ r (interp ρ x y) ⦄ := (onPoints_holds B ρ).2.2.2.1 nodes targets x y hx hy h h' h''
@[step] theorem points.lower_spec (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (h : g.planes = 2 * coords ρ - 1) :
    points.lower B x ⦃ r => Holds ρ r (lower ρ g) ⦄ := (onPoints_holds B ρ).2.2.2.2.1 x g hx h
variable (e : ρ ≠ .Huge)
include e
@[step] theorem points.sub_spec (a b : Element) (x y : Pt ρ) (ha : IsElem ρ a x) (hb : IsElem ρ b y) :
    points.sub B a b ⦃ r => IsElem ρ r (x - y) ⦄ := (((onPoints_holds B ρ).2.2.2.2.2 e).1 a b x y ha hb).1
@[step] theorem points.mul_spec (a b : Element) (x y : Pt ρ) (ha : IsElem ρ a x) (hb : IsElem ρ b y) :
    points.mul B a b ⦃ r => IsElem ρ r (x * y) ⦄ := (((onPoints_holds B ρ).2.2.2.2.2 e).1 a b x y ha hb).2.1
@[step] theorem points.inverse_spec (a : Element) (x : Pt ρ) (ha : IsElem ρ a x) :
    points.inverse B a ⦃ r => IsElem ρ r (Ring.inverse x) ⦄ := (((onPoints_holds B ρ).2.2.2.2.2 e).1 a a x x ha ha).2.2
@[step] theorem points.double_spec (a : Element) (h : ∀ c ∈ a.val, Good ρ c) : points.double B a ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧
    ∀ x, ρ ≠ .Q → IsElem ρ a x → IsElem ρ r (zed ρ * x) ⦄ := ((onPoints_holds B ρ).2.2.2.2.2 e).2.1 a h
@[step] theorem points.traces_spec : points.traces B ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧
    ∀ k (h : k < r.val.length), (ρ = .Q → k = 0) → IsScalar ρ r.val[k] (traceAt ρ k 1) ⦄ := ((onPoints_holds B ρ).2.2.2.2.2 e).2.2.1
@[step] theorem points.lane_in_spec (b : Usize) (h : b.val < 4) : points.lane_in B b ⦃ r => IsElem ρ r (laneIn ρ b.val) ⦄ :=
  (((onPoints_holds B ρ).2.2.2.2.2 e).2.2.2.1 b h).1
@[step] theorem points.lane_out_spec (b : Usize) (h : b.val < 4) : points.lane_out B b ⦃ r => IsRow ρ r.val (laneOut ρ b.val) ⦄ :=
  (((onPoints_holds B ρ).2.2.2.2.2 e).2.2.2.1 b h).2
@[step] theorem points.lagrange_spec (nodes targets : Slice Element) (x y : List (Pt ρ)) (hx : AreElems ρ nodes.val x)
    (hy : AreElems ρ targets.val y) (h : x.length ≤ 512) (h' : y.length ≤ 512) :
    points.lagrange B nodes targets ⦃ r => AreElems ρ r.val (weightTable x y) ⦄ :=
  ((onPoints_holds B ρ).2.2.2.2.2 e).2.2.2.2.1 nodes targets x y hx hy h h'
@[step] theorem points.expand_spec (a : Slice Element) (cols : Usize) (y : List (Pt ρ)) (hy : AreElems ρ a.val y) (h : 1 ≤ cols.val)
    (h' : cols.val ≤ 512) (hd : cols.val ∣ y.length) (hr : y.length / cols.val ≤ 4096) :
    points.expand B a cols ⦃ r => IsMat ρ r (expand ρ y cols.val) ∧ r.high.val = [] ⦄ :=
  ((onPoints_holds B ρ).2.2.2.2.2 e).2.2.2.2.2.1 a cols y hy h h' hd hr
@[step] theorem points.add_product_spec (out x y : Planes Self (UScalar ty)) (g g₁ g₂ : Grid) (ho : Holds ρ out g) (hx : Holds ρ x g₁)
    (hy : Holds ρ y g₂) (p : g.planes = coords ρ) (p₁ : g₁.planes = coords ρ) (p₂ : g₂.planes = coords ρ) (c₁ : g₁.count = g.count)
    (c₂ : g₂.count = g.count) : points.add_product B out x y ⦃ r =>
      Holds ρ r (g.addScaled (.ofPoints ρ g.count fun i => g₁.point ρ 0 i * g₂.point ρ 0 i) 1) ⦄ :=
  ((onPoints_holds B ρ).2.2.2.2.2 e).2.2.2.2.2.2 out x y g g₁ g₂ ho hx hy p p₁ p₂ c₁ c₂

end Refine.LargeEngine.Calls
