import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Planes
/-! The claims on planes as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
@[step] theorem Planes.new_spec (planes count : Usize) (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) :
    Planes.new B planes count ⦃ r => Holds ρ r (.zero planes.val count.val) ⦄ := (onPlanes_holds B ρ).1 planes count h hc
@[step] theorem Planes.decode_spec (b : Slice U8) (planes count bits : Usize) (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 40)
    (hw : Width ρ bits.val) : Planes.decode B b planes count bits ⦃ r =>
      Matches (Holds ρ) r (orElse .Malformed (gridOf ρ bits.val planes.val count.val (bytes b.val))) ⦄ :=
  (onPlanes_holds B ρ).2.1 b planes count bits h hc hw
variable (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
include hx
@[step] theorem Planes.words_spec : Planes.words B x ⦃ r => r.val = wordsFor ρ g.count ⦄ := ((onPlanes_holds B ρ).2.2 x g hx).1
@[step] theorem Planes.plane_spec (c : Usize) (h : c.val < g.planes) : Planes.plane B x c ⦃ r => Plane ρ g.count r.val (g.val c.val) ⦄ :=
  (((onPlanes_holds B ρ).2.2 x g hx).2.1 c h).1
@[step] theorem Planes.plane_mut_spec (c : Usize) (h : c.val < g.planes) : Planes.plane_mut B x c ⦃ r back =>
    Plane ρ g.count r.val (g.val c.val) ∧ ∀ y f, Plane ρ g.count y.val f → Holds ρ (back y) (g.setPlane c.val f) ⦄ :=
  (((onPlanes_holds B ρ).2.2 x g hx).2.1 c h).2
@[step] theorem Planes.rows_spec (a len : Usize) (h : a.val + len.val ≤ g.planes) :
    Planes.rows B x a len ⦃ r => Holds ρ r (g.rows a.val len.val) ⦄ := ((onPlanes_holds B ρ).2.2 x g hx).2.2.1 a len h
@[step] theorem Planes.part_spec (a len : Usize) (h : a.val + len.val ≤ g.count) :
    Planes.part B x a len ⦃ r => Holds ρ r (g.part a.val len.val) ⦄ := ((onPlanes_holds B ρ).2.2 x g hx).2.2.2.1 a len h
@[step] theorem Planes.encode_spec (out : alloc.vec.Vec U8) (bits : Usize) (hw : Width ρ bits.val) (hc : g.count < 2 ^ 40)
    (ho : out.val.length < 2 ^ 59) (h : g.planes * g.count < 2 ^ 52) :
    Planes.encode B x out bits ⦃ r => bytes r.val = bytes out.val ++ g.bytes ρ bits.val ⦄ :=
  ((onPlanes_holds B ρ).2.2 x g hx).2.2.2.2.1 out bits hw hc ho h
@[step] theorem Planes.add_scaled_spec (y : Planes Self (UScalar ty)) (h : Grid) (hy : Holds ρ y h) (a : U64) (s : ℤ) (ha : IsScalar ρ a s)
    (hc : h.count = g.count) (hp : g.planes ≤ h.planes) : Planes.add_scaled B x y a ⦃ r => Holds ρ r (g.addScaled h s) ⦄ :=
  (((onPlanes_holds B ρ).2.2 x g hx).2.2.2.2.2 y h hy).1 a s hc hp ha
@[step] theorem Planes.add_at_spec (y : Planes Self (UScalar ty)) (h : Grid) (hy : Holds ρ y h) (a : Usize) (hp : g.planes ≤ h.planes)
    (hc : a.val + h.count ≤ g.count) : Planes.add_at B x a y ⦃ r => Holds ρ r (g.addAt a.val h) ⦄ :=
  (((onPlanes_holds B ρ).2.2 x g hx).2.2.2.2.2 y h hy).2 a hp hc

end Refine.LargeEngine.Calls
