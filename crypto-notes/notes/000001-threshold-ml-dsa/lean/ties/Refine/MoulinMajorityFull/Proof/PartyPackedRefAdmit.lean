import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Refine.MoulinMajorityFull.Proof.PartyRefAdmitBatch
open Rust moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code ControlFlow

variable [X : MoulinMajority.Rust.Ext]

def CarriedOkPacked (t : task.Task) : Prop := ∀ v : key_share.Committee, t.kind = .Packed → CommitteeFits (bytes v.val) →
  committeeHolds (bytes v.val) (asked t).parties = true → batchAttempts (asked t).attempts.val = true →
  2 * ((committeeThreshold (bytes v.val) - 1) / 2) < (asked t).parties.length →
  packsQ (asked t).parties.length ((committeeThreshold (bytes v.val) - 1) / 2) (committeeThreshold (bytes v.val)) t.k.val t.w.val = true →
  ∃ c, batch.carried t v = ok c

omit X in
theorem kind_packed {t : task.Task} (ht : t.kind = .Packed) : (asked t).kind = 4 := by simp [asked, kindNo, ht]

theorem admit_packed {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (t : task.Task) (ht : t.kind = .Packed) (hn : Parts.Norm t) (hc : CarriedOkPacked t) (new : Bool) :
    Participant.admit p t new ⦃ o => AdmitIs t o (q.admitPacked ⟨Parts.carried X⟩ X.toTables (asked t) new) ⦄ := by
  have hm : Rel.PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.admit
  rw [ht]
  simp only [PartyQ.admitPacked]
  cases new
  · simp only [Bool.false_eq_true, if_false]
    have hrec : (asked t).keyShare = t.key_share.map (fun x => bytes x.val) := rfl
    rw [hrec]
    cases hr : t.key_share with
    | none => simp [Code.branch_none, Code.from_residual_eq]; exact .none
    | some nm =>
      simp only [Code.branch_some, bind_tc_ok, Option.map_some]
      refine spec_bind (keyShare_ref h hk hd t.committee nm) fun o ho => ?_
      have h2 : ((2 : Fin 256) : ℕ) = 2 := rfl
      have hro : (asked t).committee = bytes t.committee.val := rfl
      simp only [h2, Option.bind, hro]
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
        simp only [Code.branch_some, bind_tc_ok, Option.map_some, PartyQ.partyFits]
        have hrf : CommitteeFits (bytes rec.committee.val) := hri.committee ▸ fits.committee
        refine spec_bind (key_hash_spec hri.key) fun a ha => ?_
        refine spec_bind (task_names_spec t a) fun fi hfi => ?_
        have hfi' : fi = decide ((asked t).key = some (X.keyHash r.rho r.t)) := by
          rw [← ha]; exact Bool.eq_iff_iff.2 (by simpa using hfi)
        refine spec_bind (place_of_spec _ rec.party) fun o1 ho1 => ?_
        rw [vec_deref_val] at ho1
        have hpl : placeIn (asked t) false r.party = o1.map (·.val) := by
          rw [ho1, ← hri.party]; simp [placeIn, asked]
        rw [hpl]
        cases o1 with
        | none => simp [Code.branch_none, Code.from_residual_eq]; exact .none
        | some place =>
          have hkp : decide (task.Kind.Batch ≠ task.Kind.Packed) = true := by simp
          simp only [Code.branch_some, bind_tc_ok, Option.map_some, task.Kind.is_batch, if_true, bind_assoc_eq]
          refine spec_bind (into_u8 t.attempts) fun i hi => spec_bind (batch_attempts_spec i) fun pl hpl2 => ?_
          have hpl' : batchAttempts (asked t).attempts.val = pl := by
            apply Bool.eq_iff_iff.2; rw [hpl2, hi]; simp only [batchAttempts, asked, byte_val]; exact decide_eq_true_iff
          simp only [Std.lift, bind_tc_ok, quorum.least_set]
          refine spec_bind (committee_t_spec hrf) fun tt htt => ?_
          rw [hri.committee] at htt
          have hkind : (asked t).kind = 4 := kind_packed ht
          have hlen : t.parties.len.val = (asked t).parties.length := by simp [asked, nats]
          cases pl with
          | false =>
            try simp only [Bool.false_eq_true, if_false, ↓reduceIte, bind_tc_ok]
            refine spec_bind (committee_holds_spec hrf _) fun b1 hb1 => ?_
            have hf : framedPacked (asked t) r.committee = false := by simp [framedPacked, hpl']
            rw [hf]
            cases b1 <;> simp only [Bool.false_eq_true, if_false, if_true, spec_ok] <;> exact .none
          | true =>
            try simp only [↓reduceIte, kind_ne_eq, bind_tc_ok, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
            simp only [bind_assoc_eq]
            refine spec_bind (committee_f_spec hrf) fun f0 hf0 => ?_
            have hb : 2 * (f0.val + (UScalar.cast .Usize t.k).val) + 1 ≤ Usize.max := by
              have := hrf.le; have := hrf.most; have := Code.usize_big
              have hk : t.k.val < 256 := by have := t.k.hmax; simpa [UScalarTy.numBits] using this
              have hm := Nat.mod_le t.k.val (2 ^ UScalarTy.Usize.numBits)
              rw [hf0]; simp only [UScalar.cast_val_eq]; omega
            refine spec_bind (MoulinMajorityFull.Packed.packs_spec _ f0 tt _ _ hb) fun pk hpk => ?_
            have hpq : (asked t).pack.elim false (fun x => packsQ (asked t).parties.length ((committeeThreshold r.committee - 1) / 2)
                (committeeThreshold r.committee) x.1.val x.2.val) = pk := by
              rw [hpk]
              have hk : t.k.val < 256 := by have := t.k.hmax; simpa [UScalarTy.numBits] using this
              have hw : t.w.val < 256 := by have := t.w.hmax; simpa [UScalarTy.numBits] using this
              have hk' : (UScalar.cast .Usize t.k).val = t.k.val := by
                simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := Code.usize_big; have := Usize.max_succ_eq_pow; have e : (2 : ℕ) ^ UScalarTy.Usize.numBits = 2 ^ System.Platform.numBits := rfl; omega)
              have hw' : (UScalar.cast .Usize t.w).val = t.w.val := by
                simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := Code.usize_big; have := Usize.max_succ_eq_pow; have e : (2 : ℕ) ^ UScalarTy.Usize.numBits = 2 ^ System.Platform.numBits := rfl; omega)
              simp only [asked, ht, Option.elim, packsQ, byte_val, hk', hw', hf0, htt]
              rw [hri.committee]
              simp [nats]
            cases pk with
            | false =>
              try simp only [Bool.false_eq_true, if_false, ↓reduceIte, bind_tc_ok]
              refine spec_bind (committee_holds_spec hrf _) fun b1 hb1 => ?_
              have hf : framedPacked (asked t) r.committee = false := by simp [framedPacked, hpl', hpq]
              rw [hf]
              cases b1 <;> simp only [Bool.false_eq_true, if_false, if_true, spec_ok] <;> exact .none
            | true =>
              try simp only [↓reduceIte, bind_tc_ok]
              refine spec_bind (committee_holds_spec hrf _) fun b1 hb1 => ?_
              rw [vec_deref_val] at hb1
              have hh : committeeHolds r.committee (asked t).parties = b1 := by
                rw [← hri.committee]
                apply Bool.eq_iff_iff.2
                rw [hb1]
                simp [committeeHolds, asked, nats]
              by_cases c1 : b1 = true
              · rw [if_pos c1]
                try simp only [↓reduceIte]
                refine spec_bind (committee_f_spec hrf) fun f hf => ?_
                have hfm : (2#usize).val * f.val ≤ Usize.max := by
                  have := hrf.le; have := hrf.most; have := Code.usize_big; rw [hf]; simp; omega
                refine spec_bind (Usize.mul_spec hfm) fun i4 hi4 => ?_
                have h2f : (t.parties.len > i4) ↔ 2 * ((committeeThreshold r.committee - 1) / 2) < (asked t).parties.length := by
                  rw [← hri.committee, ← hf, ← hlen]; simp [hi4]
                have hfr : framedPacked (asked t) r.committee = decide (2 * ((committeeThreshold r.committee - 1) / 2) < (asked t).parties.length) := by
                  simp [framedPacked, hh, c1, hpl', hpq]
                by_cases c2 : t.parties.len > i4
                · rw [if_pos c2, show framedPacked (asked t) r.committee = true by rw [hfr]; simpa using h2f.1 c2, if_pos rfl]
                  rw [← hfi']
                  by_cases cf : fi = true
                  · rw [if_pos cf]
                    by_cases c3 : t.parties.len ≥ tt
                    · rw [if_pos c3]
                      have c3' : committeeThreshold r.committee ≤ (asked t).parties.length := by
                        rw [← htt, ← hlen]; exact c3
                      try simp only [task.Kind.is_batch, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
                      obtain ⟨cv, hcv⟩ := hc rec.committee ht hrf (by rw [hri.committee, hh]; exact c1) (by rw [hpl'])
                        (by rw [hri.committee]; exact h2f.1 c2)
                        (by rw [hri.committee]; simpa [asked, ht, Option.elim, byte_val] using hpq)
                      rw [hcv, bind_tc_ok]
                      have hcar : Parts.carried X (asked t) r.committee = cv := by rw [← hri.committee]; exact carried_eq hn hcv
                      rw [hcar]
                      by_cases cc : cv = true
                      · simp only [cc, if_true, bind_assoc_eq]
                        refine spec_bind (committee_hash_spec rec.committee) fun a1 ha1 => ?_
                        rw [Grant.dig_eq, bind_tc_ok, hri.committee] at *
                        have hrost : (bytes t.committee.val = bytes a1.val) = ((asked t).committee = X.hashed "cohort" [r.committee]) := by
                          rw [ha1]; rfl
                        split
                        · next hcc => exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits⟩, by simp_all⟩)
                        · next hcc => exact (spec_ok _).2 (.some ⟨rfl, rfl, ⟨hri, hro', fits⟩, by simp_all⟩)
                      · have : cv = false := by simpa using cc
                        simp only [this, Bool.false_eq_true, if_false, bind_tc_ok, spec_ok]
                        exact .some ⟨rfl, rfl, ⟨hri, hro', fits⟩, by simp [cf]⟩
                    · rw [if_neg c3]
                      have c3' : ¬ committeeThreshold r.committee ≤ (asked t).parties.length := by
                        rw [← htt, ← hlen]; exact c3
                      simp only [bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
                      exact .some ⟨rfl, rfl, ⟨hri, hro', fits⟩, by simp [c3', cf]⟩
                  · have : fi = false := by simpa using cf
                    simp only [this, Bool.false_eq_true, if_false, bind_tc_ok, spec_ok]
                    exact .some ⟨rfl, rfl, ⟨hri, hro', fits⟩, by simp⟩
                · rw [if_neg c2, show framedPacked (asked t) r.committee = false by rw [hfr]; simpa using mt h2f.2 c2]
                  exact (spec_ok _).2 .none
              · have : b1 = false := by simpa using c1
                have hf : framedPacked (asked t) r.committee = false := by simp [framedPacked, hh, this]
                rw [hf, this]
                simp only [Bool.false_eq_true, if_false, spec_ok]
                exact .none
  · simp
    exact .none
end Refine.MoulinMajorityFull.Ref
