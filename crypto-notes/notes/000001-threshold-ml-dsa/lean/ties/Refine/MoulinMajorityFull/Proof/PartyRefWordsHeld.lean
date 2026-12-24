import Refine.MoulinMajorityFull.Proof.KeyShareRead
import Refine.MoulinMajorityFull.Proof.PartyRefWords
open Common Refine.MoulinMajorityFull.Words Rust
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

def DiskFits (h : Host) : Prop := ∀ a b, h.files a = some b → b.length ≤ Usize.max

theorem own_keyShare_spec {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) (given : Slice U8) :
    Signer.own_key_share p given ⦃ o => Option.Rel (fun a b => KeyShareIs X.toTables a.1 b.1 ∧ bytes a.2.val = b.2 ∧ b.1.Fits) o
      (ownKeyShare X.toTables q (bytes given.val)) ⦄ := by
  unfold Signer.own_key_share ownKeyShare
  refine spec_bind (report_read_spec given) fun o ho => ?_
  generalize reportIn (bytes given.val) = z at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 .none)
  | @some v rd hv =>
    refine attempt_some ?_
    unfold Participant.key_share Participant.read_key_share
    dsimp only
    have hf : p.participant.host.files (Rust.fixed 64 v.committee.val) = q.party.host.files (fix 64 rd.committee) := by
      rw [h.party.host, Rust.fixed, hv.committee]
    simp only [host.Host.read, hf, bind_assoc_eq]
    cases e : q.party.host.files (fix 64 rd.committee) with
    | none =>
      simp only [bind_tc_ok, Code.branch_none, Code.from_residual_eq]
      exact (spec_ok _).2 .none
    | some b =>
      have hb := hd _ _ e
      simp only [vec, dif_pos hb, bind_tc_ok, Code.branch_some, secret.Secret.Insts.CoreOpsDerefDeref.deref]
      refine spec_bind (keyShare_read_spec v.name _) fun o ho => ?_
      simp only [Code.deref_val, alloc.vec.Vec.from_val, bytes_unbytes, hv.called] at ho
      generalize es : savedIn X.toTables rd.name b = z at ho ⊢
      cases ho with
      | none =>
        simp only [bind_tc_ok, Code.branch_none, Code.from_residual_eq]
        exact (spec_ok _).2 .none
      | @some r rec hr =>
        have fits := (savedIn_eq_some.1 es).1
        simp only [bind_tc_ok, Code.branch_some]
        unfold Participant.owns Participant.party host.Host.own_key
        have ek := hek
        rw [← h.party.host] at ek
        simp only [bind_assoc_eq]
        refine spec_bind (vec_spec _ ek) fun k hk => ?_
        refine spec_bind (committee_party_spec (by rw [hr.committee]; exact fits.committee) _) fun so hso => ?_
        rw [Code.deref_val, hk, hr.committee, h.party.host] at hso
        have rep := keyShare_reported_spec hr fits
        unfold Words.owns
        rcases so with _ | s
        · rw [← hso]
          simp only [bind_tc_ok, if_true, Code.branch_some]
          refine spec_bind rep fun y hy => ?_
          simp only [Option.map_none, if_true]
          exact (spec_ok _).2 (.some ⟨hr, hy, fits⟩)
        · rw [← hso]
          simp only [Option.map_some, bind_tc_ok]
          by_cases c : s.val = rec.party
          · have : s = r.party := UScalar.eq_of_val_eq (c.trans hr.party.symm)
            subst this
            simp only [decide_true, if_true, if_pos c, bind_tc_ok, Code.branch_some]
            refine spec_bind rep fun y hy => ?_
            exact (spec_ok _).2 (.some ⟨hr, hy, fits⟩)
          · have : ¬ s = r.party := fun e => c (e ▸ hr.party)
            simp only [decide_eq_true_eq, this, if_false, if_neg c, bind_tc_ok, Code.branch_none, Code.from_residual_eq]
            exact (spec_ok _).2 .none

theorem holds_spec {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) {k : signer.values.Reported} {d rep : Bytes}
    {x : MoulinMajority.Approvals.Report} (hk : ReportedIs X.toTables k d rep x) :
    Signer.holds p k ⦃ r => r = if Words.holds X.toTables q rep then .Ok () else .Err .KeyNotHeld ⦄ := by
  unfold Signer.holds Signer.own_report
  simp only [bind_assoc_eq]
  refine spec_bind (own_keyShare_spec h hd hek _) fun o ho => ?_
  rw [Code.deref_val, hk.report] at ho
  unfold Words.holds
  generalize ownKeyShare X.toTables q rep = z at ho ⊢
  cases ho with
  | none =>
    simp only [bind_tc_ok, Code.branch_none, Code.from_residual_eq]
    exact (spec_ok _).2 (by simp)
  | @some a b hab =>
    obtain ⟨ra, rv⟩ := a
    simp only [bind_tc_ok, Code.branch_some]
    refine spec_bind (Pₘ := fun o => o = some rv) ((spec_ok _).2 rfl) fun o ho => ?_
    subst ho
    dsimp only
    refine spec_bind (Out.same_spec _ _) fun c hc => ?_
    rw [Code.deref_val, Code.deref_val, hab.2.1, hk.report] at hc
    by_cases e : b.2 = rep
    · rw [if_pos (hc.2 e), if_pos ⟨b, rfl, e⟩]; exact (spec_ok _).2 rfl
    · have : c = false := by cases c <;> simp_all
      rw [this, if_neg (by simp), if_neg (by rintro ⟨b', hb', e'⟩; cases hb'; exact e e')]; exact (spec_ok _).2 rfl
end RefWords
end Refine.MoulinMajorityFull
