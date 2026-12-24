import Refine.Nunatak.Field
import Nunatak.Engine.Statement.Basic
/-!
# The field of the engine's checks

The engine checks its relations over GF(2^256), the field of Refine.Nunatak.Field, whose node i is the element whose bits
are those of i. This file gives it as a Field₂ of the model Nunatak.Engine, with the tag on η of the same field.
-/
noncomputable section
namespace Refine.Nunatak
open _root_.Nunatak.Engine

instance : CharP GF 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF).injective 2
instance : DecidableEq GF := Classical.decEq _
theorem gfOf_inj_lt {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : gfOf a = gfOf b) : a = b := by
  rw [← gfCode_gfOf ha, ← gfCode_gfOf hb, h]
/-- The nodes: node i is the element whose bits are those of i. -/
def gfNode (i : Fin (2 ^ 16)) : GF := gfOf i.val
theorem gfNode_inj : Function.Injective gfNode := fun a b h =>
  Fin.ext (gfOf_inj_lt (a.isLt.trans (by norm_num)) (b.isLt.trans (by norm_num)) h)
theorem gf_spare : ∃ x : GF, ∀ i, x ≠ gfNode i := ⟨gfOf (2 ^ 16), fun i h =>
  absurd (gfOf_inj_lt (by norm_num) (i.isLt.trans (by norm_num)) h) (by have := i.isLt; omega)⟩
/-- GF(2^256) as the field of the engine's checks. -/
def gfField : Field₂ := ⟨GF, gfNode, gfNode_inj, gf_spare⟩

end Refine.Nunatak
