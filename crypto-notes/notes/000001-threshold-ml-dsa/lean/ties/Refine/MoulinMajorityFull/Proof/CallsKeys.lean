import Refine.MoulinMajorityFull.Proof.CallsSpec
open Rust MoulinMajority.Approvals
open MoulinMajority moulin_majority_full.key_share
/-! # The public key that a user takes from a report -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code Shared.Games Classical Refine.MoulinMajorityFull.Values
theorem bears_spec (d : signer.values.Committee) (title : signer.values.Title) (h : CommitteeFits (bytes d.val)) :
    signer.values.Committee.bears d title ⦃ r => r = passes (bytes title.val = titleOf (bytes d.val)) .NotMeant ⦄ := by
  unfold signer.values.Committee.bears passes
  refine spec_bind (values_title_spec h) fun t ht => ?_
  rw [title_eq, bind_tc_ok, ht]
  by_cases c : bytes title.val = titleOf (bytes d.val)
  · rw [if_pos (by simp [c]), if_pos c]; exact (spec_ok _).2 rfl
  · rw [if_neg (by simpa using fun e => c (Eq.symm e)), if_neg c]; exact (spec_ok _).2 rfl

variable [X : Rust.Ext]

theorem read_fits (d : Slice U8) (fits : CommitteeFits (bytes d.val)) : ∃ r, Committee.read d = ok (some r) ∧ r.val = d.val := by
  obtain ⟨o, e, ho⟩ := spec_imp_exists (committee_read_spec d)
  rw [if_pos fits, Option.map_eq_some_iff] at ho
  obtain ⟨r, rfl, hr⟩ := ho
  exact ⟨r, e, hr⟩
theorem key_bytes {p : key_share.Report} {x : Approvals.Report} (h : ReportIs X.toTables p x) :
    (do let a ← fips.PublicKey.impl.bytes p.key
        let s ← Std.lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (some v)) ⦃ o => o.map (bytes ·.val) = some (Words.pkOf X.toTables x).encode ⦄ := by
  simp only [fips.PublicKey.impl.bytes, Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  exact congrArg some (show bytes a.val = _ by rw [ha, Code.to_slice_val]; exact h.key.2.2)
omit X in
theorem old_nil {T : Tables} {p : key_share.Report} {x : Approvals.Report} (h : ReportIs T p x) : x.origin = [] ↔ p.old = none := by
  rw [← h.old]
  rcases p.old with _ | a
  · simp
  · refine iff_of_false (fun e => ?_) (by simp)
    have := congrArg List.length e
    simp at this

theorem generated_spec (rep d : Slice U8) (fits : CommitteeFits (bytes d.val)) :
    public_key rep d ⦃ o => o.map (bytes ·.val) = generatedKey X.toTables (bytes d.val) (bytes rep.val) ⦄ := by
  obtain ⟨r, e, hr⟩ := read_fits d fits
  unfold public_key generatedKey
  rw [e, bind_tc_ok]
  refine attempt_some (spec_bind (report_on_spec r rep) fun o ho => ?_)
  rw [hr] at ho
  generalize reportOn X.toTables (bytes d.val) (bytes rep.val) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 rfl)
  | @some p x h =>
    refine attempt_some ?_
    rw [Option.bind_some]
    by_cases c : x.origin = []
    · rw [if_pos c]
      dsimp only
      rw [if_pos (by rw [(old_nil h).1 c]; rfl)]
      exact key_bytes h
    · rw [if_neg c]
      dsimp only
      rw [if_neg (by
        have := mt (old_nil h).2 c
        revert this; cases p.old <;> simp [core.option.Option.is_none])]
      exact (spec_ok _).2 rfl

theorem reshared_spec (rep d trusted : Slice U8) (fits : CommitteeFits (bytes d.val)) : reshared_key rep d trusted ⦃ o =>
    o.map (bytes ·.val) = resharedKey X.toTables (bytes d.val) (bytes rep.val) (bytes trusted.val) ⦄ := by
  obtain ⟨r, e, hr⟩ := read_fits d fits
  unfold reshared_key resharedKey
  refine spec_bind (report_read_spec trusted) fun o ho => ?_
  generalize reportIn (bytes trusted.val) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 rfl)
  | @some t y ht =>
  refine attempt_some ?_
  dsimp only
  rw [e, bind_tc_ok, Option.bind_some]
  refine attempt_some (spec_bind (report_on_spec r rep) fun o ho => ?_)
  rw [hr] at ho
  generalize reportOn X.toTables (bytes d.val) (bytes rep.val) = z at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 rfl)
  | @some p x h =>
  refine attempt_some ?_
  rw [Option.bind_some]
  have n := old_nil h
  have o := h.old
  dsimp only
  rcases eo : p.old with _ | a
  · rw [if_neg fun c => c.1 (n.2 eo)]
    exact attempt_none rfl ((spec_ok _).2 rfl)
  refine attempt_some ?_
  rw [eo] at o n
  have ne : x.origin ≠ [] := fun c => by cases n.1 c
  have o : bytes a.val = x.origin := o
  dsimp only
  rw [bytes_eq, bind_tc_ok, o, ht.called]
  by_cases c1 : x.origin = y.name
  swap
  · rw [if_neg (by simpa using c1), if_neg fun c => c1 c.2.1]; exact (spec_ok _).2 rfl
  rw [if_pos (decide_eq_true c1)]
  refine spec_bind (key_hash_spec h.key) fun a ha => spec_bind (key_hash_spec ht.key) fun b hb => ?_
  rw [bytes_eq, bind_tc_ok, ha, hb]
  by_cases c2 : X.keyHash x.rho x.t = X.keyHash y.rho y.t
  · rw [if_pos (decide_eq_true c2), if_pos ⟨ne, c1, c2⟩]; exact key_bytes h
  · rw [if_neg (by simpa using c2), if_neg fun c => c2 c.2.2]; exact (spec_ok _).2 rfl
end Refine.MoulinMajorityFull.Calls
