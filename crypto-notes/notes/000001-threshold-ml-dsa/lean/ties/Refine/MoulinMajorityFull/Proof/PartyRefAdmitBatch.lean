import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.PartyRefAdmit
open Rust moulin_majority_full.key_share moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code ControlFlow

theorem asked_injective {t t' : task.Task} (hn : Parts.Norm t) (hn' : Parts.Norm t') (h : asked t = asked t') :
    t = t' := by
  obtain ⟨k, tr, r, s, rc, n, ky, kk, ww⟩ := t
  obtain ⟨k', tr', r', s', rc', n', ky', kk', ww'⟩ := t'
  simp only [asked, Asked.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e1 : k = k' := by cases k <;> cases k' <;> simp_all [kindNo]
  subst e1
  have e2 : tr = tr' := byte_injective h2
  have e3 : r = r' := Aeneas.Std.Array.ext _ _ (bytes_injective h3)
  have e4 : s = s' := alloc.vec.Vec.ext _ _ (nats_fun h4)
  have ea : ∀ {a b : Option (Array U8 64#usize)}, a.map (fun x => bytes x.val) = b.map (fun x => bytes x.val) → a = b := by
    intro a b e
    cases a <;> cases b <;> simp_all
    exact Aeneas.Std.Array.ext _ _ e
  have ekw : kk = kk' ∧ ww = ww' := by
    by_cases hp : k = .Packed
    · subst hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h8
      exact ⟨byte_injective h8.1, byte_injective h8.2⟩
    · obtain ⟨a1, a2⟩ := hn hp; obtain ⟨b1, b2⟩ := hn' hp
      simp only at a1 a2 b1 b2
      refine ⟨a1.trans b1.symm, ?_⟩
      rw [UScalar.eq_equiv, a2, b2, e4]
  rw [e2, e3, e4, ea h5, ea h6, ea h7, ekw.1, ekw.2]

variable [X : MoulinMajority.Rust.Ext]

def CarriedOk (t : task.Task) : Prop := ∀ v : Committee, t.kind = .Batch → CommitteeFits (bytes v.val) →
  committeeHolds (bytes v.val) (asked t).parties = true → batchAttempts (asked t).attempts.val = true →
  2 * ((committeeThreshold (bytes v.val) - 1) / 2) < (asked t).parties.length → ∃ c, batch.carried t v = ok c

theorem carried_eq {t : task.Task} {v : Committee} {c : Bool} (hn : Parts.Norm t) (e : batch.carried t v = ok c) :
    Parts.carried X (asked t) (bytes v.val) = c := by
  unfold Parts.carried
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨tt, v', hn', h1, h2, h3⟩
    rw [asked_injective hn' hn h1, show v' = v from alloc.vec.Vec.ext _ _ (bytes_injective h2), Parts.value, e,
      returned_of_ok] at h3
    exact Option.some.inj h3
  · intro hc
    exact ⟨t, v, hn, rfl, rfl, by rw [Parts.value, e, returned_of_ok, hc]⟩

omit X in
theorem kind_batch {t : task.Task} (ht : t.kind = .Batch) : (asked t).kind = 2 := by simp [asked, kindNo, ht]

omit X in
theorem into_u8 (x : U8) : core.convert.IntoFrom.into core.convert.FromUsizeU8 x ⦃ y => y.val = x.val ⦄ := by
  simp [core.convert.IntoFrom.into, core.convert.num.FromUsizeU8.from_val_eq]

theorem admit_batch {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (t : task.Task) (ht : t.kind = .Batch) (hn : Parts.Norm t) (hc : CarriedOk t) (new : Bool) :
    Participant.admit p t new ⦃ o => AdmitIs t o (q.admit ⟨Parts.carried X⟩ X.toTables (asked t) new) ⦄ := by
  have hm : Rel.PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.admit
  rw [ht]
  simp only [PartyQ.admit, PartyQ.needOf, kind_batch ht]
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
          have hkind : (asked t).kind = 2 := kind_batch ht
          have hlen : t.parties.len.val = (asked t).parties.length := by simp [asked, nats]
          cases pl with
          | false =>
            try simp only [Bool.false_eq_true, if_false, ↓reduceIte, bind_tc_ok]
            refine spec_bind (committee_holds_spec hrf _) fun b1 hb1 => ?_
            have hf : framed (asked t) r.committee = false := by simp [framed, hkind, hpl']
            rw [hf]
            cases b1 <;> simp only [Bool.false_eq_true, if_false, if_true, spec_ok] <;> exact .none
          | true =>
            try simp only [↓reduceIte, kind_ne_eq, hkp, bind_tc_ok, decide_true]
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
              have hfr : framed (asked t) r.committee = decide (2 * ((committeeThreshold r.committee - 1) / 2) < (asked t).parties.length) := by
                simp [framed, hh, c1, hkind, hpl']
              by_cases c2 : t.parties.len > i4
              · rw [if_pos c2, show framed (asked t) r.committee = true by rw [hfr]; simpa using h2f.1 c2, if_pos rfl]
                have hpass : ∀ b, PartyQ.passes { carried := Parts.carried X } X.toTables q (asked t) false r.committee b =
                    (b && Parts.carried X (asked t) r.committee && decide (committeeThreshold r.committee ≤ (asked t).parties.length) &&
                      decide ((asked t).committee = X.hashed "cohort" [r.committee])) := by
                  intro b; simp [PartyQ.passes, hkind]
                rw [hpass, ← hfi']
                by_cases cf : fi = true
                · rw [if_pos cf]
                  by_cases c3 : t.parties.len ≥ tt
                  · rw [if_pos c3]
                    have c3' : committeeThreshold r.committee ≤ (asked t).parties.length := by
                      rw [← htt, ← hlen]; exact c3
                    try simp only [task.Kind.is_batch, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
                    obtain ⟨cv, hcv⟩ := hc rec.committee ht hrf (by rw [hri.committee, hh]; exact c1) (by rw [hpl'])
                      (by rw [hri.committee]; exact h2f.1 c2)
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
              · rw [if_neg c2, show framed (asked t) r.committee = false by rw [hfr]; simpa using mt h2f.2 c2]
                exact (spec_ok _).2 .none
            · have : b1 = false := by simpa using c1
              have hf : framed (asked t) r.committee = false := by simp [framed, hh, this]
              rw [hf, this]
              simp only [Bool.false_eq_true, if_false, spec_ok]
              exact .none
  · simp
    exact .none
end Refine.MoulinMajorityFull.Ref
