import Refine.FrazilRobust.Proof.Calls
import Refine.FrazilRobust.Proof.Letter.Reader
import Refine.FrazilRobust.Statement.Rows
import Refine.SeedEngineFirm.Proof.Origin
/-! # The origin in the case of a lane -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open seed_engine.program (Plan)
open seed_engine.firm.dispute (Basic)
open frazil_robust.letter (Reader)
variable (G : Plan) (row : Basic)

theorem origin_spec : case.origin G row ⦃ r => bytes r.val = originOf G row ⦄ := by
  cases row
  case Lane w _ => exact (SeedEngineFirm.Proof.origins_holds G w).1
  all_goals exact (spec_ok _).2 rfl
theorem origin_le : (originOf G row).length ≤ 31 := by
  cases row
  case Lane w _ => exact SeedEngineFirm.Proof.origin_length G w.val
  all_goals exact Nat.zero_le _
theorem bytes_ne (s t : Slice U8) : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t =
    ok (decide (s.val ≠ t.val)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, slice_eq]
variable (b : Slice U8) (r : Reader)
theorem same_short (h : b.val.length < r.val + (originOf G row).length) : case.same_origin G row b r = ok (.Err .Malformed, r) := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (origin_spec G row)
  simp [case.same_origin, e, take_err r b v.len (by simpa [← hv] using h)]
theorem same_tracks {γ β : Type} {Q : γ → Except Abort β → Prop} (h : r.val + (originOf G row).length ≤ b.val.length) {c k f}
    (hc : c ↔ (∀ w i, row = .Lane w i → originOf G row ≠ []) ∧ ((bytes b.val).drop r.val).take (originOf G row).length = originOf G row)
    (he : ∀ r', k (.Err .Order, r') ⦃ y => Q y (.error .Order) ⦄)
    (ho : ∀ r' : Reader, r'.val = r.val + (originOf G row).length → Tracks (k (.Ok (), r')) Q (f ())) :
    Tracks (case.same_origin G row b r >>= k) Q (test c .Order >>= f) := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (origin_spec G row)
  rw [← hv] at h hc ho
  obtain ⟨y, r', e', hy, hr⟩ := take_ok r b v.len (by simpa using h)
  have same : case.same_origin G row b r = ok (if c then .Ok () else .Err .Order, r') := by
    have full : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice := rfl
    simp only [case.same_origin, e, e', bind_tc_ok, uncurry_apply_pair, branch_ok, alloc.vec.Vec.is_empty, full, bytes_ne]
    have told : ((bytes b.val).drop r.val).take (bytes v.val).length = bytes v.val ↔ y.val = v.val := by
      rw [← bytes_inj, hy, bytes_take, bytes_drop]; simp
    rw [hc, told, show v.slice.val = v.val from rfl]
    by_cases q : y.val = v.val <;> simp only [q, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false] <;>
      by_cases z : v.val = [] <;> cases row <;> simp [z, bytes]
  rw [same, bind_tc_ok]
  exact .test (fun a => if_pos a ▸ ho r' (by simpa using hr)) fun a => if_neg a ▸ he r'

end Refine.FrazilRobust.Proof.Parts
