import Refine.Seed.Proof.Log

/-! # The test of a name -/

namespace Refine.Seed.Session.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result varve

/-- The test of a name, at the head of a call. -/
theorem name_test {α : Type} (a b : Std.Array U8 48#usize) (k : Bool → Result α) :
    (do let s ← lift a.to_slice; let t ← lift b.to_slice; let y ← wire.same s t; k y) = k (decide (a = b)) := by
  obtain ⟨y, e, h⟩ := spec_imp_exists (Log.Proof.same_spec a.to_slice b.to_slice)
  obtain rfl : y = decide (a = b) := Bool.eq_iff_iff.2 ((h.trans
    ⟨fun e => Std.Array.ext _ _ (by simpa using e), fun e => congrArg (·.to_slice.val) e⟩).trans decide_eq_true_iff.symm)
  simp only [lift, bind_tc_ok, e]

end Refine.Seed.Session.Proof
