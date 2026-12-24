import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.PartyRefAdmitBatch
import Refine.MoulinMajorityFull.Proof.PartyRefAdmitJoin
import Refine.MoulinMajorityFull.Proof.PartyTaskNorm
open Common
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem admit_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (hr : Words.committeeTakes X.toTables q.committee) (t : task.Task) (hn : Parts.Norm t) (hnp : t.kind ≠ .Packed)
    (hc : CarriedOk t) (hs : t.parties.val.length < 2 ^ 20) (new : Bool) :
    Participant.admit p t new ⦃ o => AdmitIs t o (q.admit ⟨Parts.carried X⟩ X.toTables (asked t) new) ⦄ := by
  cases hkd : t.kind
  · exact admit_key h hk hr.1 t hkd new
  · exact admit_batch h hk hd t hkd hn hc new
  · cases new
    · exact admit_reshare h hk hd t hkd
    · exact admit_join h hk t hkd hs
  · exact absurd hkd hnp

omit X in
theorem task_read_norm (b : Slice U8) : task.Task.read b ⦃ o => ∀ t, o = some t → Parts.Norm t ⦄ := task_read_normal b

omit X in
theorem not_packed_of {y : Bytes} {t : task.Task} (hti : taskIn y = some (asked t)) (hpk : ¬ packedTask y = true) :
    t.kind ≠ .Packed := by
  intro hk
  apply hpk
  obtain ⟨hf, he⟩ := theOne_some hti
  rw [← he, packedTask, Asked.decode hf]
  simp [Asked.parts, asked, kindNo, hk]

omit X in
theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) : m ⦃ y => P y ∧ Q y ⦄ := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists h1
  obtain ⟨y', e', hy'⟩ := spec_imp_exists h2
  rw [e] at e'
  cases Result.ok_injective e'
  exact exists_imp_spec ⟨y, e, hy, hy'⟩

theorem sound_same (p : Participant) : Participant.sound p ⦃ y => (∃ u, y.1 = .Ok u) → y.2 = p ⦄ := by
  unfold Participant.sound
  simp only [guard.clear, core.result.Result.is_err, bind_tc_ok, host.Host.sound, Bool.false_eq_true, if_false]
  cases hs : Host.sound p.host
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, if_true, alloc.collections.btree.map.BTreeMapKVGlobal.new, spec_ok]
    rintro ⟨u, hu⟩; cases hu
  · simp only [if_true, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
    first | exact fun _ => rfl | exact fun _ => trivial | trivial

end Refine.MoulinMajorityFull.Ref
