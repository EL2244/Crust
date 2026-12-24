import Refine.MoulinMajorityFull.Proof.CallsWords
import Refine.MoulinMajorityFull.Proof.PartyRefStartOpen
open Common Refine.MoulinMajorityFull.Words Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signer.values moulin_majority_full.signing
/-! # The translated approvals of a resharing give their answers -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
open Refine.MoulinMajorityFull.Code Refine.MoulinMajorityFull.Values Refine.MoulinMajorityFull.RefWords
variable [X : Rust.Ext] {p : Signer} {q : State}

/-- The tests that both approvals make: the first that fails ends the call with its error, and else the call goes on. -/
theorem move_tests {k : signer.values.GroupKey} {d rep c : Bytes} {x : Approvals.Report} (hk : GroupKeyIs X.toTables k d rep x c)
    (fits : CommitteeFits d) (old word : Std.Array U8 64#usize) (new : Committee) (fits' : CommitteeFits (bytes new.val)) (runs : U64)
    {rest : Result (core.result.Result Unit error.Error × Signer)} {post}
    (no : ∀ e, moveFails X.toTables d x (bytes old.val) (bytes new.val) (bytes word.val) runs.val = some e → post (.Err e, p))
    (yes : moveFails X.toTables d x (bytes old.val) (bytes new.val) (bytes word.val) runs.val = none → rest ⦃ post ⦄) :
    (do let a ← Committee.hash k.reported.committee
        let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a old
        if b then ok (core.result.Result.Err error.Error.NotMeant, p) else do
          let r ← GroupKey.may_move k new word
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => if runs = 0#u64 then ok (core.result.Result.Err error.Error.BadResharing, p) else rest
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Error) residual
            ok (r, p)) ⦃ post ⦄ := by
  unfold moveFails at no yes
  refine spec_bind (values_hash_spec _) fun a ha => ?_
  rw [bytes_ne, bind_tc_ok, ha, hk.reported.committee]
  by_cases c1 : bytes old.val = X.hashed "cohort" [d]
  swap
  · rw [if_pos (by simpa using fun e => c1 (Eq.symm e))]
    exact (spec_ok _).2 (no _ (if_pos c1))
  rw [if_neg (by simp [c1])]
  rw [if_neg (not_not.2 c1)] at no yes
  refine spec_bind (may_move_spec hk fits fits' word) fun r hr => ?_
  subst hr
  by_cases c2 : mayReshare d (bytes new.val)
  swap
  · simp only [if_neg c2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 (no _ (if_pos c2))
  rw [if_neg (not_not.2 c2)] at no yes
  rw [if_pos c2]
  change (core.result.Result.Insts.CoreOpsTry.branch (passes (bytes word.val = wordFor X.toTables d x (bytes new.val)) .WordDiffers) >>= _) ⦃ _ ⦄
  rw [passes]
  by_cases c3 : bytes word.val = wordFor X.toTables d x (bytes new.val)
  swap
  · rw [if_neg c3]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 (no _ (if_pos c3))
  rw [if_neg (not_not.2 c3)] at no yes
  rw [if_pos c3]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  by_cases z : runs = 0#u64
  · rw [if_pos z]
    exact (spec_ok _).2 (no _ (if_pos (by rw [z]; rfl)))
  · rw [if_neg z]
    exact yes (if_neg fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl)))

omit X in
theorem moveFails_runs {T : Tables} {d x old new word runs} (h : moveFails T d x old new word runs = none) : runs ≠ 0 := by
  unfold moveFails at h
  split_ifs at h
  assumption

theorem resharing_answers (h : Stands X p q) (k : signer.values.GroupKey) (old word : Std.Array U8 64#usize)
    (new : Committee) (runs : U64) (hk : KeyForm X.toTables k) (fits : CommitteeFits (bytes new.val)) :
    Signer.approve_resharing p k old new word runs ⦃ r =>
      Approved X id p r (approveResharing X.toTables q (bytes k.reported.committee.val) (bytes k.reported.report.val)
        (bytes k.certificate.val) (bytes old.val) (bytes new.val) (bytes word.val) runs.val) ⦄ := by
  have hs := h.holds
  unfold Signer.approve_resharing approveResharing
  refine again_bind k hk (fun e he => ?_) fun k' x hx hk' => ?_
  · rw [he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [hx]
  rw [core.result.Result.Insts.CoreOpsTry.branch]
  simp only [bind_tc_ok, signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (holds_spec hs h.disk h.key hk'.reported) fun r hr => ?_
  subst hr
  by_cases held : Words.holds X.toTables q (bytes k.reported.report.val)
  swap
  · simp only [if_neg held, if_pos held, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [if_pos held, if_neg (not_not.2 held), core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine move_tests hk' hk.1 old word new fits runs (fun e he => by rw [he]; rfl) fun he => ?_
  rw [he]
  simp only [signer.values.Reported.impl.name, Committee.as_bytes, key_share.Committee.bytes, bind_tc_ok]
  unfold Participant.approve_resharing
  simp only [bind_assoc_eq]
  refine spec_bind (approvals_reshare_spec hs.party.approvals _ _ _) fun r hr => ?_
  obtain ⟨b1, a'⟩ := r
  obtain ⟨hb, ha'⟩ := hr
  have e1 : Rust.fixed 64 k'.reported.name.val = fix 64 x.name := by rw [Rust.fixed, hk'.reported.called]
  rw [e1, Code.deref_val] at hb ha'
  obtain ⟨a, ea⟩ : ∃ a, q.party.approvals.reshare X.toTables (fix 64 x.name) (bytes new.val) runs.val = some a :=
    ⟨_, if_pos ⟨fits, moveFails_runs he⟩⟩
  rw [ea] at hb ha' ⊢
  dsimp only at hb ha'
  refine spec_bind (Pₘ := fun r => r = (b1, { p.participant with resharings := a' })) ((spec_ok _).2 rfl) fun r e => ?_
  subst e
  obtain rfl : b1 = true := hb
  exact (spec_ok _).2 ⟨⟨(), rfl, rfl⟩, { hs with party := { hs.party with approvals := ha' } }⟩

/-- A joining that the approvals refuse leaves them as they were. -/
theorem join_refused (a : resharing.approval.Approvals) (report old new : Slice U8) (runs : U64) (a')
    (h : a.join report old new runs = ok (false, a')) : a' = a := by
  have k : OkKeeps (fun z : Bool × resharing.approval.Approvals => z.1 = false → z.2 = a) (a.join report old new runs) := by
    unfold resharing.approval.Approvals.join
    repeat' first
      | exact okKeeps_pure (fun _ => rfl)
      | exact okKeeps_pure (fun c => by cases c)
      | refine okKeeps_bind fun _ => ?_
      | split
      | (rename_i z; obtain ⟨_, _⟩ := z; show OkKeeps _ (if _ then _ else _); split)
  exact k _ h rfl

theorem participant_join_refused (m : Participant) (report old new : Slice U8) (runs : U64) :
    OkKeeps (fun z : Bool × Participant => z.1 = false → z.2 = m) (Participant.approve_joining m report old new runs) := by
  unfold Participant.approve_joining
  refine okKeeps_bind fun o => okKeeps_bind' (Q := fun y => y.1 = m) ?_ fun y hy => ?_
  · split
    · exact okKeeps_pure rfl
    · exact okKeeps_bind fun _ => okKeeps_bind fun _ => okKeeps_pure rfl
  · obtain ⟨m', taken⟩ := y
    obtain rfl : m' = m := hy
    cases taken
    · refine okKeeps_bind' (Q := fun z => z.1 = false → z.2 = m'.resharings) ?_ fun z hz => ?_
      · rintro ⟨b, a'⟩ e rfl
        exact join_refused _ _ _ _ _ _ e
      · obtain ⟨b, a'⟩ := z
        refine okKeeps_pure fun c => ?_
        obtain rfl : a' = m'.resharings := hz c
        rfl
    · exact okKeeps_pure fun _ => rfl

theorem joining_answers (h : Stands X p q) (k : signer.values.GroupKey) (old word : Std.Array U8 64#usize)
    (new : Committee) (runs : U64) (hk : KeyForm X.toTables k) (fits : CommitteeFits (bytes new.val)) :
    Signer.approve_joining p k old new word runs ⦃ r =>
      Approved X id p r (approveJoining X.toTables q (bytes k.reported.committee.val) (bytes k.reported.report.val)
        (bytes k.certificate.val) (bytes old.val) (bytes new.val) (bytes word.val) runs.val) ⦄ := by
  have hs := h.holds
  unfold Signer.approve_joining approveJoining
  refine again_bind k hk (fun e he => ?_) fun k' x hx hk' => ?_
  · rw [he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [hx]
  rw [core.result.Result.Insts.CoreOpsTry.branch]
  simp only [bind_tc_ok, signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine move_tests hk' hk.1 old word new fits runs (fun e he => by rw [he]; rfl) fun he => ?_
  rw [he]
  simp only [Committee.as_bytes, key_share.Committee.bytes, bind_tc_ok]
  have same : Participant.approve_joining p.participant k'.reported.report.deref (alloc.vec.Vec.deref k'.reported.committee)
      (alloc.vec.Vec.deref new) runs ⦃ r => r.1 = false → r.2 = p.participant ⦄ := by
    obtain ⟨r, er, -⟩ := spec_imp_exists (party_join_spec hs.party k'.reported.report.deref
      (alloc.vec.Vec.deref k'.reported.committee) (alloc.vec.Vec.deref new) runs (by rw [Code.deref_val]; exact fits))
    exact exists_imp_spec ⟨r, er, participant_join_refused _ _ _ _ _ r er⟩
  refine spec_bind (Ref.spec_and (party_join_spec hs.party _ _ _ runs (by rw [Code.deref_val]; exact fits)) same) fun r hr => ?_
  obtain ⟨b1, m⟩ := r
  obtain ⟨⟨yes, no⟩, keep⟩ := hr
  simp only [Code.deref_val, hk'.reported.report, hk'.reported.committee] at yes no keep
  have lacks : ∀ a1 : Std.Array U8 64#usize, bytes a1.val = X.hashed "cohort" [bytes new.val] →
      Participant.lacks p.participant a1 = ok (q.party.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val)))) := by
    intro a1 ha1
    simp only [Participant.lacks, host.Host.lacks]
    rw [hs.party.host, Rust.fixed, ha1]; rfl
  by_cases lk : q.party.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) = true
  · obtain ⟨⟨hb, ha'⟩, hm⟩ := yes lk
    rw [if_neg (not_not.2 lk)]
    dsimp only at hb ha' hm
    generalize q.party.approvals.join X.toTables _ _ _ _ = o at hb ha' ⊢
    cases o with
    | none =>
      obtain rfl : b1 = false := hb
      obtain rfl := keep rfl
      try dsimp only
      try simp only [Bool.false_eq_true, if_false]
      refine spec_bind (values_hash_spec new) fun a1 ha1 => ?_
      rw [lacks a1 ha1, bind_tc_ok, if_pos lk]
      exact (spec_ok _).2 rfl
    | some a =>
      obtain rfl : b1 = true := hb
      rw [hm]
      exact (spec_ok _).2 ⟨⟨(), rfl, rfl⟩, { hs with party := { hs.party with approvals := ha' } }⟩
  · have lk' : q.party.host.lacks (fix 64 (committeeHash X.toTables (bytes new.val))) = false := by simpa using lk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (no lk')
    rw [if_pos lk]
    try dsimp only
    try simp only [Bool.false_eq_true, if_false]
    refine spec_bind (values_hash_spec new) fun a1 ha1 => ?_
    rw [lacks a1 ha1, bind_tc_ok, if_neg lk]
    exact (spec_ok _).2 rfl
end Refine.MoulinMajorityFull.Calls
