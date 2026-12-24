import Refine.MoulinMajorityFull.Proof.PartyRefAdmit
open Rust moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code ControlFlow
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem kind_reshare {t : task.Task} (ht : t.kind = .Resharing) : (asked t).kind = 3 := by simp [asked, kindNo, ht]

theorem admit_reshare {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (t : task.Task) (ht : t.kind = .Resharing) :
    Participant.admit p t false ⦃ o => AdmitIs t o (q.admit ⟨Parts.carried X⟩ X.toTables (asked t) false) ⦄ := by
  have hm : Rel.PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.admit
  rw [ht]
  simp only [PartyQ.admit, PartyQ.needOf, kind_reshare ht, Bool.false_eq_true, if_false]
  have h3 : ((3 : Fin 256) : ℕ) = 3 := rfl
  have hro : (asked t).committee = bytes t.committee.val := rfl
  have hrec : (asked t).keyShare = t.key_share.map (fun x => bytes x.val) := rfl
  simp only [h3, hrec, hro]
  cases hr : t.key_share with
  | none => simp [Code.branch_none, Code.from_residual_eq]; exact .none
  | some nm =>
    simp only [Code.branch_some, bind_tc_ok, Option.map_some, Option.bind]
    refine spec_bind (keyShare_ref h hk hd t.committee nm) fun o ho => ?_
    cases o with
    | none =>
      have hn : PartyQ.keyShareOf X.toTables q (bytes t.committee.val) (bytes nm.val) = none := by
        generalize PartyQ.keyShareOf X.toTables q (bytes t.committee.val) (bytes nm.val) = w at ho; cases ho; rfl
      rw [hn]
      simp [Code.branch_none, Code.from_residual_eq]; exact .none
    | some rec =>
      obtain ⟨⟨r, b⟩, hrq, hn⟩ : ∃ y, PartyQ.keyShareOf X.toTables q (bytes t.committee.val) (bytes nm.val) = some y ∧
          NeedIs (.Batch rec) (.batch y.1 y.2) := by
        generalize PartyQ.keyShareOf X.toTables q (bytes t.committee.val) (bytes nm.val) = w at ho
        cases ho with | some e => exact ⟨_, rfl, e⟩
      rw [hrq]
      obtain ⟨hri, hro', fits⟩ := hn
      simp only [Code.branch_some, bind_tc_ok]
      refine spec_bind (reshared_to_spec hm.approvals t) fun o2 ho2 => ?_
      have hrf : CommitteeFits (bytes rec.committee.val) := hri.committee ▸ fits.committee
      cases o2 with
      | none =>
        have hn : q.approvals.resharedTo (asked t) = none := by
          generalize q.approvals.resharedTo (asked t) = w at ho2; cases ho2; rfl
        rw [hn]
        simp [Code.branch_none, Code.from_residual_eq]; exact .none
      | some nr =>
        obtain ⟨nb, hnq, hnr⟩ : ∃ nb, q.approvals.resharedTo (asked t) = some nb ∧ HeldAs nr nb := by
          generalize q.approvals.resharedTo (asked t) = w at ho2
          cases ho2 with | some e => exact ⟨_, rfl, e⟩
        rw [hnq]
        simp only [Code.branch_some, bind_tc_ok, Option.map_some, PartyQ.partyFits]
        have hnf : CommitteeFits (bytes nr.val) := hnr.1 ▸ hnr.2
        refine spec_bind (party_ref h hk rec.committee hrf) fun o3 ho3 => ?_
        refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun a b => by simp) _ _) fun own hown => ?_
        refine spec_bind (Pₘ := fun fi : Bool => fi = (decide (q.partyIn X.toTables r.committee = some r.party) &&
            inOrder X.toTables (asked t) r.committee nb (r.rho, r.t))) ?_ fun fi hfi => ?_
        · have e : own = decide (q.partyIn X.toTables r.committee = some r.party) := by
            rw [← hri.committee, ← ho3, ← hri.party]
            rw [hown, decide_eq_decide]
            cases o3 with
            | none => simp
            | some z => simp only [Option.some.injEq, Option.map_some]; exact UScalar.eq_equiv _ _
          rw [← e]
          cases own
          · exact (spec_ok _).2 rfl
          · rw [if_pos rfl]
            exact spec_mono (in_order_spec t hrf hnf hri.key) fun fi hfi => by rw [hfi, hri.committee, hnr.1]; rfl
        refine spec_bind (place_of_spec _ rec.party) fun o1 ho1 => ?_
        rw [vec_deref_val] at ho1
        have hpl : placeIn (asked t) false r.party = o1.map (·.val) := by
          rw [ho1, ← hri.party]; simp [placeIn, asked]
        rw [hpl]
        cases o1 with
        | none => simp [Code.branch_none, Code.from_residual_eq]; exact .none
        | some place =>
          have hkp : decide (task.Kind.Resharing ≠ task.Kind.Packed) = true := by simp
          simp only [Code.branch_some, bind_tc_ok, Option.map_some, task.Kind.is_batch, Bool.false_eq_true, if_false,
            Std.lift, quorum.least_set]
          refine spec_bind (committee_t_spec hrf) fun tt htt => ?_
          rw [hri.committee] at htt
          try simp only [↓reduceIte, kind_ne_eq, hkp, bind_tc_ok, decide_true]
          refine spec_bind (committee_holds_spec hrf _) fun b1 hb1 => ?_
          rw [vec_deref_val] at hb1
          have hh : committeeHolds r.committee (asked t).parties = b1 := by
            rw [← hri.committee]
            apply Bool.eq_iff_iff.2
            rw [hb1]
            simp [committeeHolds, asked, nats]
          have hkind : (asked t).kind = 3 := kind_reshare ht
          have hlen : t.parties.len.val = (asked t).parties.length := by simp [asked, nats]
          by_cases c1 : b1 = true
          · rw [if_pos c1]
            try simp only [↓reduceIte]
            refine spec_bind (committee_f_spec hrf) fun f hf => ?_
            have hfm : (2#usize).val * f.val ≤ Usize.max := by
              have := hrf.le; have := hrf.most; have := Code.usize_big; rw [hf]; simp; omega
            refine spec_bind (Usize.mul_spec hfm) fun i4 hi4 => ?_
            have h2f : (t.parties.len > i4) ↔ 2 * ((committeeThreshold r.committee - 1) / 2) < (asked t).parties.length := by
              rw [← hri.committee, ← hf, ← hlen]; simp [hi4]
            have hfr : framed (asked t) r.committee = decide (2 * ((committeeThreshold r.committee - 1) / 2) < (asked t).parties.length) := by
              simp [framed, hh, c1, hkind]
            by_cases c2 : t.parties.len > i4
            · rw [if_pos c2, show framed (asked t) r.committee = true by rw [hfr]; simpa using h2f.1 c2, if_pos rfl]
              have hpass : ∀ b, PartyQ.passes { carried := Parts.carried X } X.toTables q (asked t) false r.committee b =
                  (b && decide (committeeThreshold r.committee ≤ (asked t).parties.length) &&
                    decide ((asked t).committee = X.hashed "cohort" [r.committee]) &&
                    decide (0 < q.approvals.runs (asked t) false)) := by
                intro b; simp [PartyQ.passes, hkind]
              rw [hpass, ← hfi]
              by_cases cf : fi = true
              · try simp only [cf, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
                by_cases c3 : t.parties.len ≥ tt
                · rw [if_pos c3]
                  try simp only [task.Kind.is_batch, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
                  refine spec_bind (committee_hash_spec rec.committee) fun a1 ha1 => ?_
                  rw [Grant.dig_eq, bind_tc_ok, hri.committee] at *
                  refine spec_bind (approvals_runs_spec hm.approvals t false) fun n hn => ?_
                  have c3' : committeeThreshold r.committee ≤ (asked t).parties.length := by
                    rw [← htt, ← hlen]; exact c3
                  have hrost : (bytes t.committee.val = bytes a1.val) = ((asked t).committee = X.hashed "cohort" [r.committee]) := by
                    rw [ha1]; rfl
                  have hrn : decide (n > 0#u64) = decide (0 < q.approvals.runs (asked t) false) := by
                    rw [← hn]; simp
                  split
                  · next hcc => exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits, hnr⟩, by simp_all⟩)
                  · next hcc => exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits, hnr⟩, by simp_all⟩)
                · rw [if_neg c3]
                  have c3' : ¬ committeeThreshold r.committee ≤ (asked t).parties.length := by
                    rw [← htt, ← hlen]; exact c3
                  simp only [bind_tc_ok, Bool.false_eq_true, if_false]
                  refine spec_bind (approvals_runs_spec hm.approvals t false) fun n hn => ?_
                  exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits, hnr⟩, by simp [c3']⟩)
              · have : fi = false := by simpa using cf
                simp only [this, Bool.false_eq_true, if_false, bind_tc_ok]
                refine spec_bind (approvals_runs_spec hm.approvals t false) fun n hn => ?_
                exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits, hnr⟩, by simp⟩)
            · rw [if_neg c2, show framed (asked t) r.committee = false by rw [hfr]; simpa using mt h2f.2 c2]
              exact (spec_ok _).2 .none
          · have : b1 = false := by simpa using c1
            rw [this, show framed (asked t) r.committee = false by simp [framed, hh, this]]
            simp only [Bool.false_eq_true, if_false, spec_ok]
            exact .none

end Refine.MoulinMajorityFull.Ref
