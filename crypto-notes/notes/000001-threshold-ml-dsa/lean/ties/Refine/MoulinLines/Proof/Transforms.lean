import Refine.MoulinLines.Proof.Forward
import Refine.MoulinLines.Proof.Backward
import Refine.MoulinLines.Proof.Calls
/-! # The claims on the transform -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open transform
theorem maps_stop (t : Transform) (x : Slice U64) (r : Slice U64)
    (h : Transform.forward t x = ok r ∨ Transform.backward t x = ok r) : x.length = 2 * t.roots.length := by
  unfold Transform.forward Transform.backward at h
  have key : ∃ l, Transform.length t = ok l ∧ x.len = l := h.elim
    (fun h => (of_bind h).imp fun _ h => ⟨h.1, (of_assert h.2).1⟩) fun h => (of_bind h).imp fun _ h => ⟨h.1, (of_assert h.2).1⟩
  obtain ⟨_, e, rfl⟩ := key
  simpa using mul_val e

theorem transforms : Transforms where
  maps n len h1 h17 hl := spec_mono (new_spec len h1 h17 hl) fun t ht =>
    ⟨eq_of (spec_mono (length_spec ht) fun _ e => UScalar.eq_of_val_eq (e.trans hl.symm)), fun x hx hr => by
      have fx : Fps x.val (2 ^ n) (vals x.val) := hx ▸ hr.fps
      refine ⟨spec_mono (forward_spec ht x fx) fun r e => ?_, spec_mono (backward_spec ht x fx) fun r e => ?_⟩
      · simpa only [spread, ← Fin.sum_univ_eq_sum_range] using fps_below e
      · simpa only [gather, ← Fin.sum_univ_eq_sum_range] using fps_below e⟩
  order _ := root_primitive
  new_stops := new_stops
  maps_stop := maps_stop
end Refine.MoulinLines
