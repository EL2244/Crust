import Refine.MoulinMajorityFull.Proof.PartyRefMaps
import Refine.MoulinMajorityFull.Proof.PartyRefWordsHeld
open Refine.MoulinMajorityFull.Words Rust
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem enter_spec {p q} (h : SIs p q) (nm : Std.Array U8 64#usize) (msg : Slice U8)
    (holding : Option signer.values.Holding) :
    Signer.enter p nm msg holding ⦃ p' =>
      SIs p' (Words.enter X.toTables q (Rel.dig nm) (bytes msg.val) (holding.map fun x => bytes x.val)) ⦄ := by
  unfold Signer.enter Participant.approve signer.party.approval
  simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
  refine spec_bind (hash_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  have hdig : Rel.dig a = Words.approval X.toTables (Rel.dig nm) (bytes msg.val) := by
    have e1 : List.ofFn (Rel.dig nm) = bytes nm.val := ofFn_fixed _ _ (by simp)
    rw [ha, Words.approval, e1]
    simp [Rel.dig, fixed, parts, Array.make]
    exact fixed_arr 64#usize _
  refine spec_bind (Rel.MapIs.insert Rel.dig_inj Rel.dig_cmp h.party.messages a (v' := ()) trivial) fun r hr => ?_
  obtain ⟨r1, bm⟩ := r
  obtain ⟨-, hbm⟩ := hr
  refine spec_bind (Pₘ := fun m => m = { p.participant with messages := bm }) ((spec_ok _).2 rfl) fun m hm => ?_
  subst hm
  refine spec_bind (Pₘ := fun h1 => h1 = holding) (by cases holding <;> exact (spec_ok _).2 rfl) fun h1 hh => ?_
  subst hh
  refine spec_bind (hash_spec (spells_toStr _ (by decide +kernel)) _) fun a2 ha2 => ?_
  have e2 : a2 = a := ha2.trans ha.symm
  rw [e2]
  refine spec_bind (Rel.MapIs.insert Rel.dig_inj Rel.dig_cmp h.messages a (v := (nm, h1))
    (v' := (Rel.dig nm, h1.map fun x => bytes x.val)) ⟨rfl, rfl⟩) fun r hr => ?_
  obtain ⟨r2, bm2⟩ := r
  obtain ⟨-, hbm2⟩ := hr
  refine (spec_ok _).2 ?_
  rw [hdig] at hbm hbm2
  refine { h with party := { h.party with messages := ?_ }, messages := hbm2 }
  convert hbm using 1
  funext d
  by_cases e : d = Words.approval X.toTables (Rel.dig nm) (bytes msg.val)
  · subst e; simp [Words.enter]
  · simp [Words.enter, Function.update_of_ne e]

theorem own_kept_spec {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) (given : Slice U8) :
    Signer.own_kept p given ⦃ o => Option.Rel (fun a b => bytes a.1.val = b.2 ∧
      Rel.dig a.2.1 = fix 64 b.1.called ∧ KeptOf b.1.committee (b.1.report X.toTables) a.2.2)
      o (ownKeyShare X.toTables q (bytes given.val)) ⦄ := by
  unfold Signer.own_kept
  refine spec_bind (own_keyShare_spec h hd hek given) fun o ho => ?_
  generalize ownKeyShare X.toTables q (bytes given.val) = z at ho ⊢
  cases ho with
  | none => simp only [Code.branch_none, bind_tc_ok, Code.from_residual_eq]; exact (spec_ok _).2 .none
  | @some a b hab =>
    obtain ⟨own, reported⟩ := a
    obtain ⟨hr, hw, fits⟩ := hab
    simp only [Code.branch_some, bind_tc_ok]
    refine spec_bind (committee_hash_spec _) fun a1 ha1 => spec_bind (Fips.tr_spec hr.key) fun a2 ha2 => ?_
    refine spec_bind (committee_title_spec (by rw [hr.committee]; exact fits.committee)) fun a3 ha3 => ?_
    simp only [signer.values.Title.from_bytes, bind_tc_ok]
    refine spec_bind (kept_new_spec _ _ _) fun kk hkk => (spec_ok _).2 (.some ⟨hw, ?_, ?_⟩)
    · rw [Rel.dig, fixed, hr.called]
    · rw [KeptOf, hkk, ha1, ha2, ha3, hr.committee]; rfl

theorem party_join_spec {pm : Participant} {qm : PartyQ (DutyQ batch.Ready signing.Signing) batch.Ready ApprovalsQ}
    (hm : Rel.PartyIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) pm qm)
    (report old new : Slice U8) (runs : U64) (fits : CommitteeFits (bytes new.val)) :
    Participant.approve_joining pm report old new runs ⦃ r =>
      (qm.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) = true →
        GrantAdded X.toTables qm.approvals (qm.approvals.join X.toTables (bytes report.val) (bytes old.val) (bytes new.val) runs.val)
          (r.1, r.2.resharings) ∧ r.2 = { pm with resharings := r.2.resharings }) ∧
      (qm.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) = false → r = (false, pm)) ⦄ := by
  unfold Participant.approve_joining
  refine Grant.read_bind new (fun no => absurd fits no) fun rr hrr => ?_
  dsimp only
  simp only [bind_assoc_eq]
  refine spec_bind (committee_hash_spec rr) fun a ha => ?_
  have e : host.Host.lacks pm.host a ⦃ b => b = qm.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) ⦄ := by
    unfold host.Host.lacks
    refine (spec_ok _).2 ?_
    rw [hm.host, fixed, ha, hrr.1]; rfl
  refine spec_bind e fun b hb => ?_
  subst hb
  rw [bind_tc_ok]
  generalize qm.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) = L
  cases L
  · simp only [Bool.false_eq_true, not_false_eq_true, decide_true]
    exact (spec_ok _).2 ⟨fun c => (by cases c), fun _ => rfl⟩
  · simp only [not_true_eq_false, decide_false]
    refine spec_bind (approvals_join_spec hm.approvals report old new runs) fun r hr => ?_
    obtain ⟨b, a'⟩ := r
    try dsimp only
    exact (spec_ok _).2 ⟨fun _ => ⟨hr, rfl⟩, fun c => (by cases c)⟩

end RefWords
end Refine.MoulinMajorityFull
