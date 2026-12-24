import Refine.Mqom.Proof.Basic
/-! The steps of SHAKE as contracts, which keep a kernel from unfolding the output -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result TfCore mqom tf_core.shake
variable {R : Usize}

theorem xof_eq (d : U8) : hash.xof d = ok ⟨toBits d.bv⟩ := by
  simp [hash.xof, Shake.new, Shake.absorb, Std.lift, bits, Array.make]

theorem xof_spec (d : U8) : hash.xof d ⦃ s => s.input = toBits d.bv ⦄ := xof_eq d ▸ (spec_ok _).2 rfl

theorem shake_absorb_spec (s : Shake R) (d : Slice U8) : s.absorb d ⦃ t _ => t.input = s.input ++ bits d.val ⦄ :=
  (spec_ok _).2 rfl

theorem shake_finish_spec (s : Shake R) : s.finish ⦃ x => x.input = s.input ∧ x.read = 0 ⦄ :=
  (spec_ok _).2 ⟨rfl, rfl⟩

theorem xof_bytes_spec (N : Usize) (x : Xof 168#usize) : x.bytes N ⦃ a _ => a.val = output x.input x.read N.val ⦄ :=
  (spec_ok _).2 (Array.from_val ..)

end Refine.Mqom
