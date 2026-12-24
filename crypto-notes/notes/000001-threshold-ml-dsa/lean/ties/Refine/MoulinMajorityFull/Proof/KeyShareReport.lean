import Refine.MoulinMajorityFull.Proof.KeyShareKey
open Common _root_.Rust MoulinMajority MoulinMajority.Approvals
open moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
attribute [local irreducible] pack unpack packT
variable [X : MoulinMajority.Rust.Ext]

theorem report_read_spec (b : Slice U8) :
    Report.read b ⦃ o => Option.Rel (ReportIs X.toTables) o (reportIn (bytes b.val)) ⦄ := by
  have short : ∀ r : Approvals.Report, r.Reads → ShortParts (reportParts r) := fun r h p hp => (report_short h p hp).trans_lt (by decide)
  have none' : (∀ r : Approvals.Report, r.Reads → r.write ≠ bytes b.val) → (ok none : Result (Option key_share.Report)) ⦃ o =>
      Option.Rel (ReportIs X.toTables) o (reportIn (bytes b.val)) ⦄ := fun h =>
    (spec_ok _).2 (by rw [show reportIn (bytes b.val) = none from theOne_eq_none.2 fun r x => h r x.1 x.2]; exact .none)
  unfold Report.read
  step as ⟨o, ho⟩
  rcases o with _ | l <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact none' fun r h e => ho _ (short r h) rfl ((report_write r).symm.trans e)
  obtain ⟨p, hp, hs, hl, he⟩ := ho
  obtain ⟨p0, p1, p2, p3, p4, p5, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5, p = [p0, p1, p2, p3, p4, p5] := by
    match p, (show p.length = 6 from hl) with
    | [_, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  have fail : (∀ r : Approvals.Report, r.Reads → p0 = r.committee → p1 = r.«name» → p2 = List.ofFn r.rho → p3 = packT r.t → p4 = version →
      p5 = r.origin → False) → (ok none : Result (Option key_share.Report)) ⦃ o => Option.Rel (ReportIs X.toTables) o (reportIn (bytes b.val)) ⦄ :=
    fun c => none' fun r h e => by
      have := encode_inj hs (short r h) (he.trans (e.symm.trans (report_write r)))
      simp only [reportParts, List.cons.injEq, and_true] at this
      exact c r h this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
  have len : ∀ {s : Slice U8} {y : Bytes}, bytes s.val = y → s.val.length = y.length := fun e => by rw [← e, bytes_length]
  refine vec_part_bind hp _ (by simp) fun s4 (e4 : _ = p4) => ?_
  rw [shared_ne, bind_tc_ok, vb_version, e4]
  split
  · next ne => exact fail fun _ _ _ _ _ _ e _ => of_decide_eq_true ne e
  next v4 =>
  refine vec_part_bind hp _ (by simp) fun s5 (e5 : _ = p5) => spec_bind (old_name_spec s5) fun o h5 => ?_
  rw [e5] at h5
  rcases o with _ | old <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun r h _ _ _ _ _ e => h5 (e ▸ h.2.2)
  refine vec_part_bind hp _ (by simp) fun s0 (e0 : _ = p0) => spec_bind (digest_spec s0) fun o h0 => ?_
  rcases o with _ | roster <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun r h e _ _ _ _ _ => h0 (by rw [len e0, e, h.1])
  refine vec_part_bind hp _ (by simp) fun s1 (e1 : _ = p1) => spec_bind (digest_spec s1) fun o h1 => ?_
  rcases o with _ | called <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun r h _ e _ _ _ _ => h1 (by rw [len e1, e, h.2.1])
  refine vec_part_bind hp _ (by simp) fun s2 (e2 : _ = p2) => vec_part_bind hp _ (by simp) fun s3 (e3 : _ = p3) => ?_
  refine spec_bind (read_key_spec s2 s3) fun o hk => ?_
  rw [e2, e3] at hk
  rcases o with _ | k <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · exact fail fun r _ _ _ a c _ _ => hk _ _ a c
  obtain ⟨rho, T, rfl, rfl, hk⟩ := hk
  change roster.val = _ at h0
  change called.val = _ at h1
  have r0 : bytes roster.val = p0 := by rw [h0, e0]
  have r1 : bytes called.val = p1 := by rw [h1, e1]
  rw [(reportIn_eq_some (r := ⟨p0, p1, rho, T, p5⟩)).2 ⟨⟨by simp [← r0], by simp [← r1], ?_⟩, ?_⟩]
  · exact (spec_ok _).2 (.some ⟨r0, r1, hk, h5⟩)
  · rw [← show _ = p5 from h5]; cases old <;> simp
  · rw [report_write, ← he, show p4 = version by simpa using v4]; rfl
theorem report_on_spec (r : Committee) (b : Slice U8) :
    Report.on r b ⦃ o => Option.Rel (ReportIs X.toTables) o (reportOn X.toTables (bytes r.val) (bytes b.val)) ⦄ := by
  unfold Report.on reportOn
  refine spec_bind (report_read_spec b) fun o ho => ?_
  generalize reportIn (bytes b.val) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 .none)
  | @some p x h =>
    refine attempt_some ?_
    dsimp only
    refine spec_bind (committee_hash_spec r) fun a ha => ?_
    rw [Code.array_eq, bind_tc_ok, Option.filter_some, ← h.committee, ← ha]
    simp only [fixed_inj p.committee.property a.property, bytes_inj]
    split <;> first | exact (spec_ok _).2 (.some h) | exact (spec_ok _).2 .none
end Refine.MoulinMajorityFull
