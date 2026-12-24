import Refine.MoulinMajorityFull.Proof.CallsKeys
import Refine.MoulinMajorityFull.Proof.ReshareTests
open Common Rust MoulinMajority.Approvals
open MoulinMajority moulin_majority_full.signer.values
/-! # The user's calls give their answers -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code Shared.Games Classical Refine.MoulinMajorityFull.Values ControlFlow
open Refine.MoulinMajorityFull.Early (span_scan span_loop steps8 stepsSize)

theorem report_eq (a b : signer.values.Report) : Report.Insts.CoreCmpPartialEqReport.eq a b = ok (decide (bytes a.val = bytes b.val)) := by
  unfold Report.Insts.CoreCmpPartialEqReport.eq
  rw [vec_u8_eq_ok]; simp only [bytes_inj, alloc.vec.Vec.eq_iff]

theorem sent_spec (l : Slice (U8 × signer.values.Report)) (i : U8) (r : signer.values.Report) :
    signer.values.sent l i r ⦃ b => b = true ↔ (i.val, bytes r.val) ∈ plainReports l.val ⦄ := by
  unfold signer.values.sent sent_loop
  refine span_scan stepsSize _ (fun k => (i.val, bytes r.val) ∉ plainReports (l.val.take k)) _ _ _ (by simp [plainReports]) ?_ ?_
  · intro k it it' _ hk e inv
    have hk : k.val < l.val.length := by simpa using hk
    have at' : Slice.index_usize l k = ok l.val[k.val] := by
      obtain ⟨y, ey, hy⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
      rw [ey, hy]
    have tk : plainReports (l.val.take (k.val + 1)) = plainReports (l.val.take k.val) ++ [(l.val[k.val].1.val, bytes l.val[k.val].2.val)] := by
      rw [List.take_succ_eq_append_getElem hk, plainReports, List.map_append]; rfl
    have mem : (l.val[k.val].1.val, bytes l.val[k.val].2.val) ∈ plainReports l.val := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
    simp only [sent_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, at']
    rw [tk]
    generalize l.val[k.val] = y at mem ⊢
    obtain ⟨j, s⟩ := y
    show (if j = i then _ else _ : Result _) ⦃ _ ⦄
    by_cases c : j = i
    · rw [if_pos c]
      show (Report.Insts.CoreCmpPartialEqReport.eq s r >>= _) ⦃ _ ⦄
      rw [report_eq, bind_tc_ok]
      by_cases c2 : bytes s.val = bytes r.val
      · rw [if_pos (decide_eq_true c2)]
        exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_true rfl (by rw [← c, ← c2]; exact mem)⟩)
      · rw [if_neg (by simpa using c2)]
        exact (spec_ok _).2 (.inl ⟨rfl, by simp [inv, Ne.symm c2]⟩)
    · rw [if_neg c]
      have : i.val ≠ j.val := fun e => c (UScalar.eq_of_val_eq e.symm)
      exact (spec_ok _).2 (.inl ⟨rfl, by simp [inv, this]⟩)
  · intro it it' e inv
    simp only [sent_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) (by simpa using inv)⟩

theorem senders_spec (d : Committee) (fits : CommitteeFits (bytes d.val)) (l : Slice (U8 × signer.values.Report)) (r : signer.values.Report) :
    signer.values.senders d l r ⦃ c => c.val = senders (bytes d.val) (plainReports l.val) (bytes r.val) ⦄ := by
  unfold signer.values.senders Committee.parties senders_loop
  simp only [bind_assoc_eq]
  refine spec_bind (committee_n_spec fits) fun n hn => ?_
  simp only [bind_tc_ok]
  have most := fits.most
  have en : (UScalar.cast .U8 n).val = committeeSize (bytes d.val) := by rw [UScalar.cast_val_eq]; simp; omega
  refine span_loop steps8 _ (fun k (c : Usize) => c.val = ((Finset.Icc 1 k).filter fun i => (i, bytes r.val) ∈ plainReports l.val).card)
    _ _ _ _ (by simp) ?_ ?_
  · intro k it it' c _ hk e inv
    simp only [senders_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (sent_spec l j r) fun b hb => ?_
    have le : c.val ≤ k.val := by rw [inv]; exact (Finset.card_filter_le _ _).trans (by simp)
    have ins : Finset.Icc 1 (k.val + 1) = insert (k.val + 1) (Finset.Icc 1 k.val) := by ext x; simp; omega
    rw [hj] at hb
    rw [ins, Finset.filter_insert]
    by_cases m : (k.val + 1, bytes r.val) ∈ plainReports l.val
    · rw [if_pos (hb.2 m), if_pos m, Finset.card_insert_of_notMem (by simp)]
      step as ⟨c1, hc1⟩
      exact .inl ⟨_, rfl, by rw [hc1, inv]⟩
    · rw [if_neg (mt hb.1 m), if_neg m]
      exact (spec_ok _).2 (.inl ⟨_, rfl, inv⟩)
  · intro it it' c e inv
    simp only [senders_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [inv, senders, en]; simp

variable [X : Rust.Ext]
theorem agreed_spec (d : Committee) (l : Slice (U8 × signer.values.Report)) (fits : CommitteeFits (bytes d.val)) :
    Reported.agreed d l ⦃ r => ResultIs (fun v z => ReportedIs X.toTables v (bytes d.val) z.1 z.2) r
      (match agreed X.toTables (bytes d.val) (plainReports l.val) with
        | some z => .ok z | none => .error .ReportsDisagree) ⦄ := by
  unfold Reported.agreed Reported.agreed_loop agreed
  generalize hf : (fun y : ℕ × Bytes => if committeeThreshold (bytes d.val) ≤ senders (bytes d.val) (plainReports l.val) y.2 then
    (reportOn X.toTables (bytes d.val) y.2).map (y.2, ·) else none) = f
  refine span_loop stepsSize _ (fun k (c : Committee) => c = d ∧
    (plainReports l.val).findSome? f = (plainReports (l.val.drop k)).findSome? f) _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' c _ hk e ⟨rfl, inv⟩
    have hk : k.val < l.val.length := by simpa using hk
    have at' : Slice.index_usize l k = ok l.val[k.val] := by
      obtain ⟨y, ey, hy⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
      rw [ey, hy]
    rw [List.drop_eq_getElem_cons hk, plainReports, plainReports, List.map_cons, List.findSome?_cons] at inv
    simp only [Reported.agreed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, at']
    generalize l.val[k.val] = y at inv ⊢
    obtain ⟨j, s⟩ := y
    show (signer.values.senders c l s >>= _) ⦃ _ ⦄
    refine spec_bind (senders_spec c fits l s) fun n hn => spec_bind (committee_t_spec fits) fun t ht => ?_
    have ef : f (j.val, bytes s.val) = if committeeThreshold (bytes c.val) ≤ senders (bytes c.val) (plainReports l.val) (bytes s.val) then
      (reportOn X.toTables (bytes c.val) (bytes s.val)).map (bytes s.val, ·) else none := by rw [← hf]
    dsimp only at inv
    rw [ef] at inv
    by_cases m : committeeThreshold (bytes c.val) ≤ senders (bytes c.val) (plainReports l.val) (bytes s.val)
    · rw [if_pos (by scalar_tac)]
      rw [if_pos m] at inv
      show (Reported.on c s >>= _) ⦃ _ ⦄
      refine spec_bind (reported_on_spec c s) fun o ho => ?_
      generalize reportOn X.toTables (bytes c.val) (bytes s.val) = z at ho inv
      cases ho with
      | none => exact (spec_ok _).2 (.inl ⟨_, rfl, rfl, inv⟩)
      | some h => exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [plainReports, inv]; exact h⟩)
    · rw [if_neg (by scalar_tac)]
      rw [if_neg m] at inv
      exact (spec_ok _).2 (.inl ⟨_, rfl, rfl, inv⟩)
  · rintro it it' c e ⟨rfl, inv⟩
    simp only [Reported.agreed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [inv, List.drop_eq_nil_of_le (by simp)]; rfl

theorem certified_map {v : Reported} {d rep x} (h : ReportedIs X.toTables v d rep x) (c : Signature)
    (full : Serves X.toTables (bytes c.val)) : GroupKey.certified v c.deref ⦃ r =>
      ResultIs (fun k (z : Bytes × Approvals.Report) => GroupKeyIs X.toTables k d z.1 z.2 (bytes c.val)) r
        ((rep, ·) <$> certify X.toTables d rep (bytes c.val)) ⦄ := by
  refine spec_mono (certified_spec h c.deref (by rwa [Code.deref_val])) fun r hr => ?_
  rw [Code.deref_val] at hr
  generalize certify X.toTables _ _ _ = z at hr ⊢
  cases r <;> cases z <;> exact hr

theorem trust_spec (d : Committee) (l : Slice (U8 × signer.values.Report)) (c : Signature) (title : Title)
    (fits : CommitteeFits (bytes d.val)) (full : Serves X.toTables (bytes c.val)) : GroupKey.trust d l c title ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k (bytes d.val) z.1 z.2 (bytes c.val)) r
        (trust X.toTables (bytes d.val) (plainReports l.val) (bytes c.val) (bytes title.val)) ⦄ := by
  unfold GroupKey.trust trust
  refine spec_bind (bears_spec d title fits) fun r hr => ?_
  subst hr
  by_cases t : bytes title.val = titleOf (bytes d.val)
  swap
  · simp only [passes, if_neg t, if_pos t, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  simp only [passes, if_pos t, if_neg (not_not.2 t), core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (agreed_spec d l fits) fun r hr => ?_
  generalize agreed X.toTables _ _ = z at hr ⊢
  rcases z with _ | ⟨rep, x⟩ <;> cases r <;> try exact hr.elim
  · obtain rfl : _ = _ := hr
    simp only [bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rename_i v
  have h : ReportedIs X.toTables v (bytes d.val) rep x := hr
  simp only [bind_tc_ok, Committee.as_bytes, key_share.Committee.bytes]
  refine spec_bind (generated_spec _ _ (by rw [Code.deref_val]; exact fits)) fun o ho => ?_
  rw [Code.deref_val, Code.deref_val, h.report] at ho
  rw [← ho]
  cases o with
  | none =>
    rw [if_pos (by rfl)]
    simp only [core.option.Option.ok_or, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  | some k =>
    rw [if_neg (by simp)]
    simp only [core.option.Option.ok_or, bind_tc_ok]
    exact certified_map h c full

theorem trustReshared_spec (d : Committee) (l : Slice (U8 × signer.values.Report)) (c : Signature) (k : GroupKey) (title : Title)
    (fits : CommitteeFits (bytes d.val)) (fits' : CommitteeFits (bytes k.reported.committee.val)) (full : Serves X.toTables (bytes c.val)) :
    GroupKey.reshared d l c k title ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k (bytes d.val) z.1 z.2 (bytes c.val)) r
        (trustReshared X.toTables (bytes d.val) (plainReports l.val) (bytes c.val) (bytes k.reported.committee.val)
          (bytes k.reported.report.val) (bytes title.val)) ⦄ := by
  unfold GroupKey.reshared trustReshared
  refine spec_bind (bears_spec d title fits) fun r hr => ?_
  subst hr
  by_cases t : bytes title.val = titleOf (bytes d.val)
  swap
  · rw [if_pos (.inl t)]
    simp only [passes, if_neg t, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  simp only [passes, if_pos t, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (bears_spec _ title fits') fun r hr => ?_
  subst hr
  by_cases t' : bytes title.val = titleOf (bytes k.reported.committee.val)
  swap
  · rw [if_pos (.inr t')]
    simp only [passes, if_neg t', bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [if_neg fun c => c.elim (· t) (· t')]
  simp only [passes, if_pos t', bind_tc_ok]
  refine spec_bind (agreed_spec d l fits) fun r hr => ?_
  generalize agreed X.toTables _ _ = z at hr ⊢
  rcases z with _ | ⟨rep, x⟩ <;> cases r <;> try exact hr.elim
  · obtain rfl : _ = _ := hr
    simp only [bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rename_i v
  have h : ReportedIs X.toTables v (bytes d.val) rep x := hr
  simp only [bind_tc_ok, Committee.as_bytes, key_share.Committee.bytes]
  refine spec_bind (reshared_spec _ _ _ (by rw [Code.deref_val]; exact fits)) fun o ho => ?_
  rw [Code.deref_val, Code.deref_val, Code.deref_val, h.report] at ho
  rw [← ho]
  cases o with
  | none =>
    rw [if_pos (by rfl)]
    simp only [core.option.Option.ok_or, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  | some k =>
    rw [if_neg (by simp)]
    simp only [core.option.Option.ok_or, bind_tc_ok]
    exact certified_map h c full

theorem trusts : Trust X := ⟨agreed_spec, trust_spec, trustReshared_spec⟩
end Refine.MoulinMajorityFull.Calls
