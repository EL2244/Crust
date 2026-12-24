import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealLaw
open Refine.MoulinMajorityFull.Batch.Party
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem party_fieldOf_law {H0 : Here G} (cls : params.Params) (hcls : ClassReads cls (G.params H0.l.task.committee))
    (hS : Start H0) : ∀ x s a2 a3 sz pts0 c pts (count : Usize), At H0 3 x s → SizesIs sz H0.l.task.plan →
    SizesMade sz pts0 c pts → (true = true → Key.DealtAt H0.l.task H0.l.party ((partyRole X.K).own s) pts0) →
    Moulin_majority_fullBatchPreparing.openOpenerInst.prepRunningInst.rid x = ok a2 →
    Rust.bytes a3.val = nuOf s → count.val = 5632 * H0.l.task.attempts →
    ∃ o1 v6, Moulin_majority_fullBatchPreparing.openOpenerInst.prepRunningInst.link x = ok o1 ∧
      batch.field_of o1 { params := cls, f := fOf H0.l.task, rid := a2, first_salt := a3 } pts count = ok v6 := by
  intro x H a2 a3 sz pts0 c pts count hAt hsz hsm hdt hrid hnu hcount
  obtain ⟨⟨⟨hx, hn0, hb, hsl⟩, ht, hi, hst, hfit, hA, hSA, hr64, htr, hlenb⟩, hF, hn, hpast, -, hrd, -⟩ := hAt
  obtain ⟨S₀, kr, htb⟩ := hS.batch
  obtain ⟨hK32, -, -, -⟩ := batch_counts hS.ok hfit.task htb
  obtain ⟨hk1, hk2, -⟩ := hdt rfl
  have hkeep : pts.kept = pts0.kept ∧ pts.kept_q = pts0.kept_q := by
    by_cases hpl : (pts0.plain : alloc.vec.Vec field.Fp).val = []
    · obtain ⟨-, e⟩ := hsm.1 hpl; rw [e]; exact ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, e1, e2⟩ := hsm.2 hpl; exact ⟨e1, e2⟩
  have hcnt : 5632 * H0.l.task.attempts ≤ (H0.l.task.plan.count H0.l.task true).1 ∧ 5632 * H0.l.task.attempts ≤ (H0.l.task.plan.count H0.l.task true).2 := by
    rw [htb]; simp only [Plan.count, Task.plan, Task.attempts, if_true]; omega
  have hp : Check.Tab Check.IsP ((pts.kept : alloc.vec.Vec field.Fp).val.take count.val) (5632 * H0.l.task.attempts)
      fun j => (H0.l.task.plan.points H0.l.task H0.l.party H.own true j).1 := by
    rw [hkeep.1, hcount]; exact hk1.take hcnt.1
  have hq : Check.Tab Check.IsQ ((pts.kept_q : alloc.vec.Vec field.Fq).val.take count.val) (5632 * H0.l.task.attempts)
      fun j => (H0.l.task.plan.points H0.l.task H0.l.party H.own true j).2 := by
    rw [hkeep.2, hcount]; exact hk2.take hcnt.2
  have hrid2 : a2 = x.rid := by simpa [Moulin_majority_fullPrepRunning.rid] using hrid.symm
  subst hrid2
  have hlk : (pts.kept : alloc.vec.Vec field.Fp).val.length ≥ count.val := by
    rw [hkeep.1, hk1.len, hcount]; exact hcnt.1
  have hlq : (pts.kept_q : alloc.vec.Vec field.Fq).val.length ≥ count.val := by
    rw [hkeep.2, hk2.len, hcount]; exact hcnt.2
  have hspec : batch.field_of (some x) { params := cls, f := fOf H0.l.task, rid := x.rid, first_salt := a3 } pts count ⦃ _ => True ⦄ := by
    unfold batch.field_of
    step*
    have hsl0 : ∀ {α : Type} (l : List α) (n : ℕ), List.slice 0 n l = l.take n := fun l n => by simp [List.slice]
    rw [hsl0, v_post] at s_post
    rw [hsl0, v1_post] at s1_post
    have e : 2816 * H0.l.task.candidates = 5632 * H0.l.task.attempts := by rw [cands_two hS.k0]; ring
    have hnew : H.l.task.receivers = ∅ := by rw [ht, htb]; rfl
    refine spec_mono (Audit.field_meets (X := X) hx hS.ok (ht ▸ hfit.task) hnew (by rw [ht]; exact hK32)
      (fun h => hrd le_rfl h) _ ⟨Audit.ClassReads.is (by rw [ht]; exact hcls), by rw [← ht]; exact fOf_val hx.group, hx.sid hn0, hnu⟩
      H0.l.task.plan s s1 (by rw [s_post, ht, hi, e, Plan.cx_plain hS.k0]; exact hp)
      (by rw [s1_post, ht, hi, e, Plan.cx_plain hS.k0]; exact hq)) fun _ _ => trivial
  obtain ⟨v, ev, -⟩ := spec_imp_exists hspec
  exact ⟨some x, v, rfl, ev⟩
end Refine.MoulinMajorityFull.Batch
