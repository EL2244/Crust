import Refine.GyreHelpedBatch.Statement.Values
/-! # Packed sharings and roots

The tables of a geometry, the lanes and points that they give, the test of degree, the roots and characters of opened values, and
the two calls by which helpers and programs read points and shows. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- **Tables.** `Geometry::new` gives the tables of each valid shape and refuses all others. -/
def Makes : Prop := ∀ m h k : Usize, pack.Geometry.new m h k ⦃ r => match r with
  | some x => IsGeometry x ⟨m, h, k⟩
  | none => ¬ Valid ⟨m, h, k⟩ ⦄
/-- **Lanes, points and fit.** On the points `v` of all helpers, `lanes` gives the lanes of the polynomial through them, and
`fits` says whether they lie on one of degree at most `d`. On lanes, `at` gives a helper's point of the public value. -/
def Reads : Prop := ∀ x g, IsGeometry x g →
  (∀ (s : Slice U32) v, Holds s.val (ofFn v) → x.lanes s ⦃ r => Holds r.val (ofFn (throughLanes g.κ univ v)) ⦄ ∧
    ∀ d : Usize, d.val < 2 ^ 32 → x.fits s d ⦃ b => b = true ↔ FitsOn (M := g.M) univ d v ⦄) ∧
  ∀ (j : Fin g.M) (j' : Usize) (s : Slice U32) l, j'.val = j → Holds s.val (ofFn l) →
    x.at j' s ⦃ r => r.val = (At g.κ (helperPt j) l).val ⦄
/-- **Roots.** Inverses of a list (zero at zero), the quadratic character, the square root in `[0, (q - 1)/2]` and the cube root. -/
def Roots : Prop :=
  (∀ (s : Slice U32) v, Holds s.val v → Small v → field.inverses s ⦃ r => Holds r.val (v.map (·⁻¹)) ⦄) ∧
  ∀ (a : U32) (x : Fq), a.val = x.val →
    field.chi a ⦃ r => r.val = (Circuit.chi x).val ⦄ ∧ field.is_non_residue a ⦃ b => b = true ↔ ¬ IsSquare x ⦄ ∧
    field.low_root a ⦃ r => r.map (·.val) = if IsSquare x then some (Gyre.Circuit.root x).val else none ⦄ ∧
    field.cube_root a ⦃ r => r.map (·.val) = if x ≠ 0 ∧ ∃ y : Fq, y ^ 3 = x then some (x ^ 1862315).val else none ⦄
def Packs : Prop := Wide → Makes ∧ Reads ∧ Roots
/-- **Views.** `View::at` gives the point of a public value and `Show::value` the value of a show. With 0 where no root is given, the roots
are those that the model's circuit takes. -/
def Views : Prop :=
  (∀ κ w t (l : Slice U32) o, IsView κ w t → Holds l.val (ofFn o) → w.at l ⦃ r => r.val = (At κ t o).val ⦄) ∧
  (∀ s x, IsShow s x → s.value ⦃ r => r.val = x.value.val ⦄) ∧
  ∀ (a : U32) (x : Fq), a.val = x.val → field.low_root a ⦃ r => (r.getD 0#u32).val = (Circuit.sqRoot x).val ⦄ ∧
    field.cube_root a ⦃ r => (r.getD 0#u32).val = (Circuit.cubeRoot x).val ⦄
end Refine.GyreHelpedBatch
