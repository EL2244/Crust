import Refine.RimeStamped.Proof.BatchSigned
/-! # batch.rs: all calls of the coordinator -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust rime Batch
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
theorem coordinates [rime.Ext] (hX : Computes φ O) (R : Links φ κ) (h1 : R.begun = IsBegun) (h2 : R.listed = IsListed) (h3 : R.ready = IsReady O)
    (h4 : R.signing = IsSigning O) (hy : Serves O y g) : Coordinates O R y g := by
  have k := hy.keyed
  have other {a : Array U8 64#usize} (h : dig a ≠ g.gid) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a y.gid = ok true := by
    rw [ne_gid, k.gid, decide_eq_true h]
  constructor <;> try simp only [h1, h2, h3, h4]
  · exact begin_spec k.row k.gid
  · exact fun _ _ _ v h => committed_spec k h v
  · exact fun _ _ _ _ h => bind_spec k.row.mem h
  · exact fun _ _ _ _ v h => bound_spec hX k h v
  · exact fun x salt ctx msg => plain_spec k.row x salt ctx msg
  · exact fun _ _ _ _ _ ctx msg h room => sign_spec hX k h ctx msg room
  · exact fun _ _ _ _ v h => Batch.signed_spec hX hy h v
  refine ⟨fun _ _ _ h => h.gid, fun _ _ _ _ h => h.b.gid, fun _ _ _ _ _ h => h.l.b.gid, fun _ _ _ _ h => h.l.elim fun _ h => h.b.gid,
    fun x v h => ?_, fun x v h => ?_, fun x c m h => ?_, fun x v h => ?_⟩
  · unfold batch.Batch.committed; rw [other h, bind_tc_ok, if_pos rfl]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · unfold batch.Listed.bound; rw [other h, bind_tc_ok, if_pos rfl]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · unfold batch.Ready.sign; rw [other h, bind_tc_ok, if_pos rfl]; exact (spec_ok _).2 rfl
  · unfold batch.Signing.signed; rw [other h, bind_tc_ok, if_pos rfl]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Mldsa87.StampedTie
