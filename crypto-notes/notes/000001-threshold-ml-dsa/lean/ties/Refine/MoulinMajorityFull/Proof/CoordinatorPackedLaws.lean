import Refine.MoulinMajorityFull.Proof.CoordinatorPackedCheck
import Refine.MoulinMajorityFull.Proof.CoordinatorPackedDeal
import Refine.MoulinMajorityFull.Proof.PackedRunFlow
open _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.batch moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {d : Relay} {D D₀ : RunState G} {hb : CoordinatorPart} {i : Party G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun
variable [X : MoulinMajority.Rust.Ext]

theorem runState_pk_audits (ok' : Packed.Ok D₀.l.task) {cls} (hcls : ClassReads cls (G.params D₀.l.task.committee)) {ld on} {dr : audit.Drawn} {dy : Slice field.Fq}
    (M : PackedMid D₀ hb.first ld d D) (o : RoundsOn D₀.l.task views cls D on) (hd : Audit.DrawnIs dr D₀.l.task D.drawn.audited D.drawn.rows)
    (hy : Audit.Tab Audit.IsQ dy.val (2816 * D₀.l.task.candidates) D.dy) :
    Meets X.toTables (runStateLine D₀.l.task) endKind (dr.test d on hb.first dy ld) ((RunState.after false false).run D) (runStateLine D₀.l.task d)
      fun r x' w => r = .Ok () ∧ PackedAt D₀ hb.first 5 x' w.2 ∧ views.Keeps 4 D w.2 ∧ role.own w.2 = role.own D := by
  obtain ⟨⟨A, tf⟩, f4⟩ := M
  obtain ⟨rfl, o2, o3, o4⟩ := o
  have n : D.l.n = 4 := by have := A.next; omega
  have one := A.one
  have et := A.runState.2.1
  have hC := A.runState.1.group
  rw [← et] at one f4 hd hy hcls o2 ok'
  have K : D.l.task.attempts ≠ 0 := by have := (Packed.attempts_le ok').1; omega
  refine meets_weaken (runState_audit A.runState.1 A.before.attempts n K (A.audited (by omega)) hd on hb.first ld (audits_of hC.is one f4 rfl rfl)
    ⟨Audit.ClassReads.is hcls, o2, o3, o4⟩ dy hy false false) (fun _ _ a => a) ?_
  rintro r d' ⟨_, _⟩ ⟨rfl, rfl, e⟩
  exact ⟨rfl, ⟨⟨⟨e, et, A.runState.2.2⟩, A.before, A.next, A.past, A.one, A.audited, A.same⟩, tf⟩, keeps_refl, rfl⟩
theorem runState_pk_laws (ok' : Packed.Ok D₀.l.task) (laws : ring.HeldLaws X) (nu : bytes (hb.fresh.val[0]!).val = D₀.nu) (dr : bytes (hb.fresh.val[1]!).val = D₀.dr)
    {cls} (hcls : ClassReads cls (G.params D₀.l.task.committee)) (i) :
    PackedRun.Laws Moulin_majority_fullBatchPreparing (runStateLine D₀.l.task) role (PackedAt D₀ hb.first) (PackedMid D₀ hb.first) D₀.l.task i cls (some hb) false
      (X.ora (.a D₀.key.rho)) views where
  quorumFits d _ h := ⟨d.quorum, rfl, h.1.runState.2.1 ▸ h.1.runState.1.group.is⟩
  sid d _ h := ⟨d.rid, rfl, h.1.runState.1.sid h.1.runState.2.2.1⟩
  linked _ _ _ := ⟨none, rfl, rfl, fun _ u => absurd u (Option.not_mem_none _)⟩
  hashes _ _ _ := ⟨none, _, rfl, rfl⟩
  fresh _ _ _ h e := (fresh_eq 1#usize (by simp) e).trans (dr.trans h.1.same.2.2.1.symm)
  deal _ _ _ tries more data _ _ _ A ht fi th ed _ _ e0 := by exact runState_pk_deal ok' nu tries more data A ht fi th ed e0
  rounded _ _ _ _ _ _ _ e := by simp [prep.Running.link.default] at e
  entries _ _ _ _ _ _ e := by simp [prep.Running.link.default] at e
  shown _ _ _ _ _ _ _ _ _ := by
    rw [if_neg (by simp)]; exact (spec_ok _).2 rfl
  carry _ _ _ _ _ _ _ _ A lo hi hγ gr sh fa ed := by exact runState_pk_carry ok'.packed A lo hi hγ gr sh fa ed
  audits d _ ld on dr dy M o hd hy := by
    simp only [batch.audited, Moulin_majority_fullBatchPreparing.audit, runState_after, Bool.false_eq_true, if_false] at hy ⊢
    exact runState_pk_audits ok' hcls M o hd hy
  checks _ _ _ _ A h3 hc := by exact runState_pk_checks ok' laws A h3 (by simpa using hc)
def runStateSetting (D₀ : RunState G) (hb : CoordinatorPart) (cls : params.Params) (pk : fips.PublicKey) : Setting G Relay (RunState G) :=
  ⟨Moulin_majority_fullBatchPreparing, runStateLine D₀.l.task, role, PackedAt D₀ hb.first, PackedMid D₀ hb.first, D₀.l.task, D₀.l.party, cls, some hb, some pk, false,
    X.ora (.a D₀.key.rho), views⟩
end Refine.MoulinMajorityFull.Coordinator
