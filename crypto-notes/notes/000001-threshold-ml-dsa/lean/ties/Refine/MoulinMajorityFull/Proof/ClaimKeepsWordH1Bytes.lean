import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Agree
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Duty
open _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables} {hist : List Point}

theorem CommitteeFits.short {d : Bytes} (h : CommitteeFits d) : d.length < 2 ^ 100 := by
  have := h.most
  rw [h.length]; omega
theorem approvalBytes_reshare {q : SignerQ B W} (H : ApprovalBytes X hist q.party.approvals) (x : Report) {new : Bytes}
    (n : ℕ) (fits : CommitteeFits new) (pt : committeePt new ∈ hist) : ApprovalBytes X hist (reshareQ X q x new n).party.approvals := by
  refine ⟨fun key d m e => ?_, H.2⟩
  simp only [reshareQ, added, Function.update_apply] at e
  split_ifs at e with c
  · cases e; exact ⟨by rw [c]; exact ofFn_fix 64 _ (hashed_length ..), fits.short, pt⟩
  · exact H.1 key d m e
theorem approvalBytes_join {q : SignerQ B W} (H : ApprovalBytes X hist q.party.approvals) (x : Report) {old new : Bytes}
    (n : ℕ) (fo : CommitteeFits old) (fn : CommitteeFits new) (po : committeePt old ∈ hist) (pn : committeePt new ∈ hist) :
    ApprovalBytes X hist (joinQ X q x old new n).party.approvals := by
  refine ⟨H.1, fun key jq m e => ?_⟩
  simp only [joinQ, added, Function.update_apply] at e
  split_ifs at e with c
  · cases e; exact ⟨by rw [c]; exact ofFn_fix 64 _ (hashed_length ..), fn.short, fo.short, pn, po⟩
  · exact H.2 key jq m e
theorem grantBytes_reshared {d : Hosts G} {rs : List (ℕ × Bytes × Bytes)} (H : GrantBytes X hist rs d.grants) (s : List Bytes) (h : Party G) (joins : Bool)
    {x : Report} {old new : Bytes} (n : ℕ) (ro : x.committee = X.hashed "cohort" [old]) (fo : CommitteeFits old)
    (fn : CommitteeFits new) (title : titleOf old = titleOf new)
    (rise : orderNo (labelOf old) < orderNo (labelOf new)) (po : committeePt old ∈ hist) (pn : committeePt new ∈ hist)
    (ao : ∀ u ∈ rs, u.2.2 = X.hashed "cohort" [old] → u.2.1 = old) (an : ∀ u ∈ rs, u.2.2 = X.hashed "cohort" [new] → u.2.1 = new) :
    GrantBytes X hist rs (received X d s h joins x old new n).grants := by
  intro g hg nm
  rcases List.mem_append.1 hg with hg | hg
  · rw [List.eq_of_mem_replicate hg]
    exact ⟨old, new, fo.short, fn.short, ro.symm, rfl, ⟨title, rise⟩, Iff.rfl, po, pn, fun u hu e => ao u hu (e.trans ro), an⟩
  · exact H g hg nm
end Refine.MoulinMajorityFull
