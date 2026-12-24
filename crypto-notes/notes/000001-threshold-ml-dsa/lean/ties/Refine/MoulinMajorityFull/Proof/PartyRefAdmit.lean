import Refine.MoulinMajorityFull.Proof.PartyRefStart
open Refine.MoulinMajorityFull.Rel
open Rust moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code ControlFlow

theorem place_of_spec (s : Slice U8) (seat : U8) :
    participant.place_of s seat ⦃ o => o.map (·.val) = (nats s.val).findIdx? (· = seat.val) ⦄ := by
  unfold participant.place_of place_of_loop
  refine Early.span_scan Early.stepsSize _ (fun k => ∀ j (hj : j < k), j < s.val.length → s.val[j]! ≠ seat) _ _ _
    (fun _ h _ => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro i it it' _ hi e hI
    have hi' : i.val < s.val.length := by simpa using hi
    simp only [place_of_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec s i hi') fun x hx => ?_
    split
    · next hxs =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      symm
      simp only [Option.map_some]
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simpa [nats] using hi', by simp [nats, ← hx, hxs], fun j hj => ?_⟩
      have := hI j hj (by omega)
      simp only [nats, List.getElem_map, decide_eq_true_eq]
      intro c
      exact this (by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact UScalar.eq_of_val_eq c)
    · next hxs =>
      refine (spec_ok _).2 (.inl ⟨rfl, fun j hj hj' => ?_⟩)
      by_cases c : j = i.val
      · subst c; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj']; simpa [hx] using hxs
      · exact hI j (by omega) hj'
  · intro it it' e hI
    simp only [place_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    symm
    simp only [Option.map_none]
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [nats, List.length_map] at hj
    have := hI j (by simp [Slice.len] at *; omega) hj
    simp only [nats, List.getElem_map, decide_eq_false_iff_not]
    intro c
    exact this (by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact UScalar.eq_of_val_eq c)

variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem kind_ne_eq (a b : task.Kind) :
    core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind a b = ok (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant]

omit X in
theorem kind_key {t : task.Task} (ht : t.kind = .KeyGeneration) : (asked t).kind = 1 := by simp [asked, kindNo, ht]

theorem then_lacks {p : Participant} {q : RefRuns.QM} (h : MTie p q) (r : key_share.Committee) (b : Bool) :
    (if b = true then (do let a ← key_share.Committee.hash r; Participant.lacks p a) else ok false : Result Bool) ⦃ x =>
      x = (b && q.host.lacks (digOf (X.hashed "cohort" [bytes r.val]))) ⦄ := by
  have hm : PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  cases b
  · exact (spec_ok _).2 rfl
  · rw [if_pos rfl]
    refine spec_bind (committee_hash_spec r) fun a ha => ?_
    unfold Participant.lacks host.Host.lacks
    refine (spec_ok _).2 ?_
    rw [hm.host, fixed, ha]; rfl

theorem admit_key {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q)
    (hr : CommitteeFits q.committee) (t : task.Task) (ht : t.kind = .KeyGeneration) (new : Bool) :
    Participant.admit p t new ⦃ o => AdmitIs t o (q.admit ⟨Parts.carried X⟩ X.toTables (asked t) new) ⦄ := by
  have hm : PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.admit
  rw [ht]
  simp only [PartyQ.admit, PartyQ.needOf, kind_key ht, Fin.val_one, Option.bind, PartyQ.partyFits]
  cases new
  · simp only [Bool.false_eq_true, if_false, committee_clone, bind_tc_ok]
    have hr' : CommitteeFits (bytes p.committee.val) := hm.committee ▸ hr
    refine spec_bind (committee_n_spec hr') fun n hn => ?_
    have hfits : (if t.parties.len = n then ok (decide (t.attempts = 0#u8)) else ok false : Result Bool) =
        ok (decide ((asked t).parties.length = committeeSize q.committee ∧ (asked t).attempts = 0)) := by
      rw [← hm.committee, ← hn]
      have e1 : (asked t).parties.length = t.parties.len.val := by simp [asked, nats]
      have e2 : ((asked t).attempts = 0) ↔ t.attempts = 0#u8 := by
        simp only [asked]
        exact ⟨fun e => UScalar.eq_of_val_eq (by simpa using congrArg Fin.val e), fun e => by rw [e]; rfl⟩
      by_cases c : t.parties.len = n
      · rw [if_pos c, e1, c]; simp [e2]
      · rw [if_neg c, e1]
        simp only [ok.injEq]
        symm; simp only [decide_eq_false_iff_not, not_and]
        exact fun e => absurd (UScalar.eq_of_val_eq e) c
    rw [hfits, bind_tc_ok]
    refine spec_bind (party_ref h hk p.committee hr') fun o ho => ?_
    rw [hm.committee] at ho
    cases o with
    | none =>
      rw [← ho]
      simp [Code.branch_none, Code.from_residual_eq]
      exact .none
    | some seat =>
      rw [← ho]
      simp only [Code.branch_some, bind_tc_ok, Option.map_some]
      refine spec_bind (then_lacks h p.committee _) fun fi hfi => ?_
      rw [hm.committee] at hfi
      rw [← hfi]
      clear hfi hfits
      refine spec_bind (place_of_spec _ seat) fun o1 ho1 => ?_
      rw [vec_deref_val] at ho1
      have hpl : placeIn (asked t) false seat.val = o1.map (·.val) := by
        rw [ho1]; simp [placeIn, asked]
      rw [hpl]
      cases o1 with
      | none => simp [Code.branch_none, Code.from_residual_eq]; exact .none
      | some place =>
        have hkp : decide (task.Kind.KeyGeneration ≠ task.Kind.Packed) = true := by simp
        simp only [Code.branch_some, bind_tc_ok, Option.map_some, task.Kind.is_batch, Bool.false_eq_true, if_false,
          Std.lift, quorum.least_set]
        refine spec_bind (committee_t_spec hr') fun tt htt => ?_
        rw [hm.committee] at htt
        simp only [if_true, kind_ne_eq, hkp, bind_tc_ok]
        refine spec_bind (committee_holds_spec hr' _) fun b1 hb1 => ?_
        rw [vec_deref_val] at hb1
        have hh : committeeHolds q.committee (asked t).parties = b1 := by
          rw [← hm.committee]
          apply Bool.eq_iff_iff.2
          rw [hb1]
          simp [committeeHolds, asked, nats]
        have hkind : (asked t).kind = 1 := kind_key ht
        by_cases c1 : b1 = true
        · rw [if_pos c1]
          refine spec_bind (committee_f_spec hr') fun f hf => ?_
          have hfm : (2#usize).val * f.val ≤ Usize.max := by
            have := hr'.le; have := hr'.most; have := Code.usize_big; rw [hf]; simp; omega
          refine spec_bind (Usize.mul_spec hfm) fun i4 hi4 => ?_
          have hlen : t.parties.len.val = (asked t).parties.length := by simp [asked, nats]
          have h2f : (t.parties.len > i4) ↔ 2 * ((committeeThreshold q.committee - 1) / 2) < (asked t).parties.length := by
            rw [← hm.committee, ← hf, ← hlen]; simp [hi4]
          have hfr : framed (asked t) q.committee = decide (2 * ((committeeThreshold q.committee - 1) / 2) < (asked t).parties.length) := by
            simp [framed, hh, c1, hkind]
          by_cases c2 : t.parties.len > i4
          · rw [if_pos c2, show framed (asked t) q.committee = true by rw [hfr]; simpa using h2f.1 c2, if_pos rfl]
            have hpass : ∀ b, PartyQ.passes { carried := Parts.carried X } X.toTables q (asked t) false q.committee b =
                (b && decide (committeeThreshold q.committee ≤ (asked t).parties.length) &&
                  decide ((asked t).committee = X.hashed "cohort" [q.committee]) && decide (0 < q.keyGens)) := by
              intro b; simp [PartyQ.passes, hkind]
            rw [hpass]
            have hkg : decide (p.key_generations > 0#u64) = decide (0 < q.keyGens) := by
              rw [← hm.keyGens]; simp
            by_cases cf : fi = true
            · simp only [cf, if_true, bind_tc_ok, bind_assoc_eq]
              by_cases c3 : t.parties.len ≥ tt
              · rw [if_pos c3]
                simp only [task.Kind.is_batch, Bool.false_eq_true, if_false, bind_tc_ok, if_true, bind_assoc_eq]
                refine spec_bind (committee_hash_spec p.committee) fun a ha => ?_
                rw [Grant.dig_eq, bind_tc_ok, hm.committee] at *
                have hrost : (bytes t.committee.val = bytes a.val) = ((asked t).committee = X.hashed "cohort" [q.committee]) := by
                  rw [ha]; rfl
                have c3' : committeeThreshold q.committee ≤ (asked t).parties.length := by
                  rw [← htt, ← hlen]; exact c3
                split
                · next hc => exact (spec_ok _).2 (.some ⟨rfl, rfl, hm.committee, by simp_all⟩)
                · next hc => exact (spec_ok _).2 (.some ⟨rfl, rfl, hm.committee, by simp_all⟩)
              · rw [if_neg c3]
                have c3' : ¬ committeeThreshold q.committee ≤ (asked t).parties.length := by
                  rw [← htt, ← hlen]; exact c3
                simp only [bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
                exact .some ⟨rfl, rfl, hm.committee, by simp [c3']⟩
            · simp only [Bool.eq_false_iff.2 cf, Bool.false_eq_true, if_false, bind_tc_ok, spec_ok]
              exact .some ⟨rfl, rfl, hm.committee, by simp⟩
          · rw [if_neg c2, show framed (asked t) q.committee = false by rw [hfr]; simpa using mt h2f.2 c2]
            exact (spec_ok _).2 .none
        · have : b1 = false := by simpa using c1
          rw [this]
          simp only [Bool.false_eq_true, if_false, spec_ok]
          rw [show framed (asked t) q.committee = false by simp [framed, hh, this]]
          exact .none
  · simp
    exact .none
end Refine.MoulinMajorityFull.Ref
