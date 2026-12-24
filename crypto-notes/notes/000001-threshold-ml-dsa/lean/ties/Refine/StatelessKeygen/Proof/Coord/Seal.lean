import Refine.StatelessKeygen.Statement.Coordinator
import Refine.StatelessKeygen.Proof.Write
/-! # The digest of a coordinator's disk -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 str8)

theorem disk_digest_spec [Outside] {C : Calls} (law : Laws C) (w : Words64) (key body : Slice U8) (hk : key.val.length < 2 ^ 48)
    (hb : body.val.length < 2 ^ 50) : stored.disk_digest key body ⦃ r =>
      bytes r.val = C.G "coordinator-disk" (str8 (bytes key.val) ++ bytes body.val) ⦄ := by
  have := big64 w
  unfold stored.disk_digest
  simp only [lift, bind_tc_ok]
  step as ⟨c, ec⟩
  step with code_string_spec c key (by simp [ec]; omega) as ⟨c1, e1, l1⟩
  step with code_fixed_spec c1 body (by simp [ec] at l1; omega) as ⟨c2, e2, l2⟩
  refine spec_mono (view_spec law _ _ (by simp) (by simp [ec] at l1 ⊢; omega)) fun r e => ?_
  rw [e "coordinator-disk" rfl, deref_val, e2, e1, ec]; simp

end Refine.StatelessKeygen.Coord
