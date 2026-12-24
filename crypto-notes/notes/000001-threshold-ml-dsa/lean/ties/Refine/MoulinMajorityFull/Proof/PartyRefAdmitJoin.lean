import Refine.MoulinMajorityFull.Proof.PartyRefAdmitReshare
open Common
open Rust moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code ControlFlow
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem partyIn_pos {q : RefRuns.QM} {X' : Tables} {d : Bytes} {s : ℕ} (h : q.partyIn X' d = some s) : 1 ≤ s := by
  unfold PartyQ.partyIn partyOf at h
  cases e : (List.range (committeeSize d)).find? (fun p => hostAt d p = q.host.ek X') with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; simp at h; omega

theorem admit_join {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q)
    (t : task.Task) (ht : t.kind = .Resharing) (hs : t.parties.val.length < 2 ^ 20) :
    Participant.admit p t true ⦃ o => AdmitIs t o (q.admit ⟨Parts.carried X⟩ X.toTables (asked t) true) ⦄ := by
  have hm : Rel.PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.admit
  rw [ht]
  simp only [PartyQ.admit, PartyQ.needOf, kind_reshare ht, if_true]
  have h3 : ((3 : Fin 256) : ℕ) = 3 := rfl
  simp only [h3]
  refine spec_bind (approvals_joined_spec hm.approvals t) fun o ho => ?_
  cases o with
  | none =>
    have hn : q.approvals.joined (asked t) = none := by
      generalize q.approvals.joined (asked t) = w at ho; cases ho; rfl
    rw [hn]
    simp [Code.branch_none, Code.from_residual_eq]; exact .none
  | some j =>
    obtain ⟨jq, hjq, hj⟩ : ∃ jq, q.approvals.joined (asked t) = some jq ∧ JoinIs X.toTables j jq := by
      generalize q.approvals.joined (asked t) = w at ho
      cases ho with | some e => exact ⟨_, rfl, e⟩
    rw [hjq]
    simp only [Code.branch_some, bind_tc_ok, Option.map_some, Option.bind, PartyQ.partyFits]
    have hnf : CommitteeFits (bytes j.new.val) := hj.new.1 ▸ hj.new.2
    have hof : CommitteeFits (bytes j.old.val) := hj.old.1 ▸ hj.old.2
    refine spec_bind (party_ref h hk j.new hnf) fun o1 ho1 => ?_
    rw [hj.new.1] at ho1
    cases o1 with
    | none =>
      rw [← ho1]
      simp [Code.branch_none, Code.from_residual_eq]; exact .none
    | some st =>
      rw [← ho1]
      have hst : 1 ≤ st.val := partyIn_pos ho1.symm
      obtain ⟨⟨rho, T⟩, hkm, hkk⟩ := hj.keyOf
      have hkey : keyOf jq.key = some (rho, T) := Option.mem_def.1 hkm
      simp only [Code.branch_some, bind_tc_ok, Option.map_some, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      rw [hkey, Option.elim_some]
      refine spec_bind (in_order_spec t hof hnf hkk) fun fi0 hfi0 => ?_
      refine spec_bind (then_lacks h j.new fi0) fun fi hfi => ?_
      rw [hfi0, hj.old.1, hj.new.1] at hfi
      have hlen : t.parties.len.val = (asked t).parties.length := by simp [asked, nats]
      have hc : (UScalar.cast UScalarTy.Usize st).val = st.val := by
        rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have b := st.hBounds
        rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e, UScalarTy.U8_numBits_eq] at b ⊢ <;> omega
      simp only [Std.lift, bind_tc_ok]
      have hadd : t.parties.len.val + (UScalar.cast UScalarTy.Usize st).val ≤ Usize.max := by
        have e : t.parties.len.val = t.parties.val.length := by simp
        have := Code.usize_big; have b := st.hBounds; rw [hc, e]; simp only [UScalarTy.numBits] at b; omega
      refine spec_bind (Usize.add_spec hadd) fun i2 hi2 => ?_
      have hsub : (1#usize).val ≤ i2.val := by
        have e1 : (1#usize).val = 1 := rfl
        rw [e1, hi2, hc]; omega
      refine spec_bind (Usize.sub_spec hsub) fun place hplace => ?_
      have hpl : placeIn (asked t) true st.val = some place.val := by
        have e1 : (1#usize).val = 1 := rfl
        rw [hplace.1, hi2, hc, hlen, e1]; simp [placeIn]
      rw [hpl]
      simp only [Option.bind]
      have hkp : decide (task.Kind.Resharing ≠ task.Kind.Packed) = true := by simp
      simp only [task.Kind.is_batch, Bool.false_eq_true, if_false, bind_tc_ok, Std.lift, quorum.least_set]
      refine spec_bind (committee_t_spec hof) fun tt htt => ?_
      rw [hj.old.1] at htt
      try simp only [↓reduceIte, kind_ne_eq, hkp, bind_tc_ok, decide_true]
      refine spec_bind (committee_holds_spec hof _) fun b1 hb1 => ?_
      rw [vec_deref_val] at hb1
      have hh : committeeHolds jq.old (asked t).parties = b1 := by
        rw [← hj.old.1]
        apply Bool.eq_iff_iff.2
        rw [hb1]
        simp [committeeHolds, asked, nats]
      have hkind : (asked t).kind = 3 := kind_reshare ht
      by_cases c1 : b1 = true
      · rw [if_pos c1]
        try simp only [↓reduceIte]
        refine spec_bind (committee_f_spec hof) fun f hf => ?_
        have hfm : (2#usize).val * f.val ≤ Usize.max := by
          have := hof.le; have := hof.most; have := Code.usize_big; rw [hf]; simp; omega
        refine spec_bind (Usize.mul_spec hfm) fun i4 hi4 => ?_
        have h2f : (t.parties.len > i4) ↔ 2 * ((committeeThreshold jq.old - 1) / 2) < (asked t).parties.length := by
          rw [← hj.old.1, ← hf, ← hlen]; simp [hi4]
        have hfr : framed (asked t) jq.old = decide (2 * ((committeeThreshold jq.old - 1) / 2) < (asked t).parties.length) := by
          simp [framed, hh, c1, hkind]
        by_cases c2 : t.parties.len > i4
        · rw [if_pos c2, show framed (asked t) jq.old = true by rw [hfr]; simpa using h2f.1 c2, if_pos rfl]
          have hpass : ∀ b, PartyQ.passes { carried := Parts.carried X } X.toTables q (asked t) true jq.old b =
              (b && decide (committeeThreshold jq.old ≤ (asked t).parties.length) &&
                decide ((asked t).committee = X.hashed "cohort" [jq.old]) &&
                decide (0 < q.approvals.runs (asked t) true)) := by
            intro b; simp [PartyQ.passes, hkind]
          rw [hpass, ← hfi]
          by_cases cf : fi = true
          · try simp only [cf, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
            by_cases c3 : t.parties.len ≥ tt
            · rw [if_pos c3]
              try simp only [task.Kind.is_batch, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
              refine spec_bind (committee_hash_spec j.old) fun a1 ha1 => ?_
              rw [Grant.dig_eq, bind_tc_ok]
              rw [hj.old.1] at ha1
              refine spec_bind (approvals_runs_spec hm.approvals t true) fun n hn => ?_
              have c3' : committeeThreshold jq.old ≤ (asked t).parties.length := by
                rw [← htt, ← hlen]; exact c3
              have hrost : decide (bytes t.committee.val = bytes a1.val) =
                  decide ((asked t).committee = X.hashed "cohort" [jq.old]) := by
                rw [ha1]; rfl
              have hrn : decide (n > 0#u64) = decide (0 < q.approvals.runs (asked t) true) := by
                rw [← hn]; simp
              rw [hrost, hrn]
              split
              · next hcc =>
                have hR : (asked t).committee = X.hashed "cohort" [jq.old] := of_decide_eq_true hcc
                exact (spec_ok _).2 (Option.Rel.some ⟨rfl, rfl, hj, by
                  simp only [cf, decide_eq_true c3', decide_eq_true hR, Bool.true_and]⟩)
              · next hcc =>
                have hR : ¬ (asked t).committee = X.hashed "cohort" [jq.old] := fun e => hcc (decide_eq_true e)
                exact (spec_ok _).2 (Option.Rel.some ⟨rfl, rfl, hj, by
                  simp only [decide_eq_false hR, Bool.and_false, Bool.false_and]⟩)
            · rw [if_neg c3]
              have c3' : ¬ committeeThreshold jq.old ≤ (asked t).parties.length := by
                rw [← htt, ← hlen]; exact c3
              simp only [bind_tc_ok, Bool.false_eq_true, if_false]
              refine spec_bind (approvals_runs_spec hm.approvals t true) fun n hn => ?_
              simp only [Bool.false_eq_true, if_false, spec_ok]
              exact Option.Rel.some ⟨rfl, rfl, hj, by simp only [decide_eq_false c3', Bool.and_false, Bool.false_and]⟩
          · have : fi = false := by simpa using cf
            simp only [this, Bool.false_eq_true, if_false, bind_tc_ok]
            refine spec_bind (approvals_runs_spec hm.approvals t true) fun n hn => ?_
            simp only [Bool.false_eq_true, if_false, spec_ok]
            exact Option.Rel.some ⟨rfl, rfl, hj, by simp only [Bool.false_and]⟩
        · rw [if_neg c2, show framed (asked t) jq.old = false by rw [hfr]; simpa using mt h2f.2 c2]
          exact (spec_ok _).2 .none
      · have : b1 = false := by simpa using c1
        have hfr0 : framed (asked t) jq.old = false := by
          unfold framed; rw [hh, this]; rfl
        rw [this, hfr0]
        simp only [Bool.false_eq_true, if_false, spec_ok]
        exact Option.Rel.none
end Refine.MoulinMajorityFull.Ref
