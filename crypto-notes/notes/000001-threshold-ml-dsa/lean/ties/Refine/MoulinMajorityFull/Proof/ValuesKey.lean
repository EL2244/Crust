import Refine.MoulinMajorityFull.Proof.FipsVerify
import Refine.MoulinMajorityFull.Proof.KeyShareReport
import Refine.MoulinMajorityFull.Proof.Values
import Refine.MoulinMajorityFull.Proof.ValuesSig
/-! # Reported keys and key files of signer/values.rs -/
open Common Refine.MoulinMajorityFull.Words _root_.Rust MoulinMajority MoulinMajority.Approvals
open moulin_majority_full.key_share moulin_majority_full.signer.values
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games Classical Refine.MoulinMajorityFull.Values
open moulin_majority_full.signer
attribute [local irreducible] pack unpack packT

/-- The hash tr of the public key of the report x: the first 64 bytes of H on its encoding. -/
noncomputable def trOf (X : Tables) (x : Approvals.Report) : Bytes := take 64 (X.H (Words.pkOf X x).encode)
/-- The value v holds the committee d and the bytes rep, which read on d as the report x. It also holds the name in x and
the message that a certificate on rep signs. -/
structure ReportedIs (X : Tables) (v : values.Reported) (d rep : Bytes) (x : Approvals.Report) : Prop where
  committee : bytes v.committee.val = d
  report : bytes v.report.val = rep
  on : reportOn X d rep = some x
  called : bytes v.«name».val = x.«name»
  holding : bytes v.holding.val = X.holding rep
/-- The key value k holds such a report, the encoding of its public key, the hash tr, and the certificate c, which
verifies on the message that certifies rep. -/
structure GroupKeyIs (X : Tables) (k : values.GroupKey) (d rep : Bytes) (x : Approvals.Report) (c : Bytes) : Prop where
  reported : ReportedIs X k.reported d rep x
  key : bytes k.«public».val = (Words.pkOf X x).encode
  hash : bytes k.hash.val = trOf X x
  certificate : bytes k.certificate.val = c
  verifies : Words.verifies X x (X.holding rep) c
/-- Both results are values that P relates, or both are the same error. -/
def ResultIs {α β : Type} (P : α → β → Prop) : core.result.Result α error.Error → Except error.Error β → Prop
  | .Ok a, .ok b => P a b | .Err e, .error e' => e = e' | _, _ => False
/-- GroupKey::certified after Reported::on. It gives the report that rep holds on the committee d, BadKeyFile if there is
none, and CertificateFalse if c does not verify under its key. -/
noncomputable def certify (X : Tables) (d rep c : Bytes) : Except error.Error Approvals.Report := match reportOn X d rep with
  | none => .error .BadKeyFile
  | some x => if Words.verifies X x (X.holding rep) c then .ok x else .error .CertificateFalse
/-- GroupKey::from_stored: the committee, the bytes of the report, the report and the certificate. It gives BadKeyFile if
the file has no three parts or its committee is refused, and else the error of certify. -/
noncomputable def storedKey (X : Tables) (y : Bytes) : Except error.Error (Bytes × Bytes × Approvals.Report × Bytes) := match fileParts y with
  | none => .error .BadKeyFile
  | some (d, rep, c) => if committeeTakes X d then (fun x => (d, rep, x, c)) <$> certify X d rep c else .error .BadKeyFile
theorem storedKey_toOption (X : Tables) (y : Bytes) :
    (storedKey X y).toOption.map (fun z => (z.1, z.2.2.1, z.2.1)) = Words.fromStored X y := by
  unfold storedKey Words.fromStored certify
  rcases fileParts y with _ | ⟨d, rep, c⟩
  · rfl
  dsimp only
  split_ifs
  swap
  · rfl
  rcases reportOn X d rep with _ | x
  · rfl
  dsimp only
  split_ifs <;> rfl
theorem storedKey_takes {X : Tables} {y d rep x c} (h : storedKey X y = .ok (d, rep, x, c)) :
    fileParts y = some (d, rep, c) ∧ committeeTakes X d ∧ certify X d rep c = .ok x := by
  unfold storedKey at h
  split at h
  · cases h
  next d' rep' c' e =>
  split_ifs at h with t
  cases f : certify X d' rep' c' <;> rw [f] at h <;> cases h
  exact ⟨e, t, f⟩
/-- If c has the 3,309 bytes of a signature, then 256 bytes of H on its first 48 bytes serve SampleInBall. Bytes of
another length meet it at once. -/
def Serves (X : Tables) (c : Bytes) : Prop := c.length = 3309 → Fips.Full (X.H (c.take 48))

variable [X : MoulinMajority.Rust.Ext] {v : values.Reported} {k : values.GroupKey} {d rep c : Bytes} {x : Approvals.Report}
theorem reported_on_spec (r : values.Committee) (b : values.Report) : values.Reported.on r b ⦃ o =>
    Option.Rel (fun v x => ReportedIs X.toTables v (bytes r.val) (bytes b.val) x) o (reportOn X.toTables (bytes r.val) (bytes b.val)) ⦄ := by
  unfold values.Reported.on
  refine spec_bind (report_on_spec r _) fun o ho => ?_
  rw [Code.deref_val] at ho
  generalize e : reportOn X.toTables (bytes r.val) (bytes b.val) = y at ho ⊢
  cases ho with
  | none => exact attempt_none rfl ((spec_ok _).2 .none)
  | some h =>
    refine attempt_some (spec_bind (holding_spec _) fun m hm => ?_)
    rw [values_committee_clone, bind_tc_ok, Code.vec_clone, bind_tc_ok]
    exact (spec_ok _).2 (.some ⟨rfl, rfl, e, h.called, by rwa [Code.deref_val] at hm⟩)
omit X in
theorem reported_report (v : values.Reported) : values.Reported.impl.report v = ok v.report := by
  simp [values.Reported.impl.report, Code.vec_clone]
theorem Values.again_on (h : ReportedIs X.toTables v d rep x) {β : Type} {e : error.Error}
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible error.Error) key_share.Report → Result β} {post}
    (c : ∀ p, ReportIs X.toTables p x → f (.Continue p) ⦃ post ⦄) :
    (do let o ← Report.on v.committee v.report.deref
        let r ← core.option.Option.ok_or o e
        let c ← core.result.Result.Insts.CoreOpsTry.branch r; f c) ⦃ post ⦄ := by
  refine spec_bind (report_on_spec _ _) fun o ho => ?_
  rw [Code.deref_val, h.committee, h.report, h.on] at ho
  cases ho with
  | some p => exact or_some (c _ p)
theorem reported_is_spec (h : ReportedIs X.toTables v d rep x) (fits : CommitteeFits d) (kept : values.Kept) : v.is kept ⦃ r =>
    r = passes (keptOf kept = [X.hashed "cohort" [d], trOf X.toTables x, Approvals.titleOf d]) .NotMeant ⦄ := by
  unfold values.Reported.is passes
  refine again_on h fun p hp => spec_bind (Fips.tr_spec hp.key) fun t ht => spec_bind (values_hash_spec _) fun a ha => ?_
  refine spec_bind (values_title_spec (h.committee ▸ fits)) fun u hu => spec_bind (kept_new_spec ..) fun w hw => ?_
  rw [kept_eq, bind_tc_ok, hw, ha, ht, hu, h.committee]
  change (if decide (_ = [_, trOf X.toTables x, _]) = true then _ else _) ⦃ _ ⦄
  by_cases c : keptOf kept = [X.hashed "cohort" [d], trOf X.toTables x, Approvals.titleOf d] <;> simp [c]
theorem certified_spec (h : ReportedIs X.toTables v d rep x) (s : Slice U8) (full : Serves X.toTables (bytes s.val)) :
    values.GroupKey.certified v s ⦃ r =>
      ResultIs (fun k x => GroupKeyIs X.toTables k d rep x (bytes s.val)) r (certify X.toTables d rep (bytes s.val)) ⦄ := by
  unfold values.GroupKey.certified certify
  rw [h.on]
  refine again_on h fun p hp => spec_bind (Fips.verifies_spec hp.key _ s fun e => full (by rwa [bytes_length])) fun b hb => ?_
  rw [Code.deref_val, h.holding] at hb
  replace hb := hb.trans (words_verifies X.toTables x _ _).symm
  dsimp only
  split
  swap
  · next no => rw [if_neg (mt hb.2 no)]; exact (spec_ok _).2 rfl
  next yes =>
  rw [if_pos (hb.1 yes)]
  simp only [fips.PublicKey.impl.bytes, Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (Fips.tr_spec hp.key) fun t ht => ?_
  step as ⟨w, hw⟩
  exact ⟨h, by rw [ha, Code.to_slice_val]; exact hp.key.2.2, ht, congrArg bytes hw, hb.1 yes⟩
theorem again_spec (k : values.GroupKey) (full : Serves X.toTables (bytes k.certificate.val)) : k.again ⦃ r =>
    ResultIs (fun k' x => GroupKeyIs X.toTables k' (bytes k.reported.committee.val) (bytes k.reported.report.val) x (bytes k.certificate.val)) r
      (certify X.toTables (bytes k.reported.committee.val) (bytes k.reported.report.val) (bytes k.certificate.val)) ⦄ := by
  simp only [values.GroupKey.again, values.GroupKey.Insts.CoreOpsDerefDerefReported.deref, reported_report, bind_tc_ok]
  refine spec_bind (reported_on_spec _ _) fun o ho => ?_
  generalize e : reportOn X.toTables (bytes k.reported.committee.val) (bytes k.reported.report.val) = y at ho
  cases ho with
  | none => exact or_none rfl (by rw [certify, e]; rfl)
  | some h =>
    have := certified_spec h k.certificate.deref (by rwa [Code.deref_val])
    rw [Code.deref_val] at this
    exact or_some this
theorem GroupKeyIs.again (h : GroupKeyIs X.toTables k d rep x c) (full : Serves X.toTables c) :
    k.again ⦃ r => ∃ k', r = .Ok k' ∧ GroupKeyIs X.toTables k' d rep x c ⦄ := by
  refine spec_mono (again_spec k (h.certificate ▸ full)) fun r hr => ?_
  rw [h.reported.committee, h.reported.report, h.certificate, certify, h.reported.on] at hr
  dsimp only at hr
  rw [if_pos h.verifies] at hr
  cases r with
  | Ok k' => exact ⟨_, rfl, hr⟩
  | Err _ => exact hr.elim
theorem from_stored_spec (b : Slice U8) (hb : b.val.length < 2 ^ 61) (full : ∀ z ∈ fileParts (bytes b.val), Serves X.toTables z.2.2) :
    values.GroupKey.from_stored b ⦃ r =>
      ResultIs (fun k z => GroupKeyIs X.toTables k z.1 z.2.1 z.2.2.1 z.2.2.2) r (storedKey X.toTables (bytes b.val)) ⦄ := by
  unfold values.GroupKey.from_stored storedKey
  refine spec_bind (spans_spec b _) fun o ho => ?_
  have game := ho.game (by rwa [bytes_length])
  rcases o with _ | l
  · refine or_none rfl ?_
    suffices fileParts (bytes b.val) = none by rw [this]; rfl
    refine Option.bind_eq_none_iff.2 fun p hp => ?_
    split
    · exact (game _ hp rfl).elim
    · rfl
  obtain ⟨p, hp, hl, parts⟩ := game
  obtain ⟨d, rep, c, rfl⟩ := List.length_eq_three.1 hl
  have file : fileParts (bytes b.val) = some (d, rep, c) := by rw [fileParts, hp]; rfl
  rw [file]
  refine or_some (vec_part_bind parts _ (by simp) fun s0 (e0 : _ = d) => spec_bind (committee_from_bytes_spec s0) fun r hr => ?_)
  rw [e0] at hr
  dsimp only
  by_cases takes : committeeTakes X.toTables d
  swap
  · rw [if_neg takes] at hr ⊢
    cases r with
    | Ok _ => cases hr
    | Err _ => rw [core.result.Result.ok, bind_tc_ok]; exact or_none rfl rfl
  rw [if_pos takes] at hr ⊢
  cases r with
  | Err _ => cases hr
  | Ok r =>
  obtain rfl : bytes r.val = d := by rw [← e0]; exact congrArg bytes (Except.ok.inj hr)
  rw [core.result.Result.ok, bind_tc_ok]
  refine or_some (vec_part_bind parts _ (by simp) fun s1 (e1 : _ = rep) => ?_)
  step as ⟨w, hw⟩
  obtain rfl : bytes w.val = rep := by rw [hw, e1]
  refine spec_bind (reported_on_spec r w) fun o ho => ?_
  generalize e : reportOn X.toTables (bytes r.val) (bytes w.val) = y at ho
  cases ho with
  | none => exact or_none rfl (by rw [certify, e]; rfl)
  | some h =>
    refine or_some (vec_part_bind parts _ (by simp) fun s2 (e2 : _ = c) => ?_)
    subst e2
    refine spec_mono (certified_spec h s2 (full _ file)) fun r hr => ?_
    generalize certify X.toTables _ _ _ = z at hr ⊢
    cases r <;> cases z <;> exact hr
theorem may_move_spec (h : GroupKeyIs X.toTables k d rep x c) (fits : CommitteeFits d) {n : values.Committee} (fits' : CommitteeFits (bytes n.val))
    (w : Array U8 64#usize) : k.may_move n w ⦃ r => r = if mayReshare d (bytes n.val) then passes (bytes w.val = X.hashed "word"
      [Approvals.titleOf d, X.hashed "cohort" [d], X.hashed "cohort" [bytes n.val], trOf X.toTables x]) .WordDiffers else .Err .BadResharing ⦄ := by
  have e := h.reported.committee
  subst e
  simp only [values.GroupKey.may_move, values.GroupKey.Insts.CoreOpsDerefDerefReported.deref, bind_tc_ok]
  refine spec_bind (may_reshare_to_spec fits fits') fun r hr => ?_
  subst hr
  unfold passes
  by_cases m : mayReshare (bytes k.reported.committee.val) (bytes n.val) <;>
    simp only [m, if_true, if_false, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err, spec_ok]
  refine spec_bind (values_title_spec fits) fun t ht => spec_bind (values_hash_spec _) fun a ha => ?_
  refine spec_bind (values_hash_spec _) fun a' ha' => spec_bind (resharing_word_spec ..) fun o ho => ?_
  rw [bytes_eq, bind_tc_ok, ho, ht, ha, ha', h.hash]
  split <;> simp_all
end Refine.MoulinMajorityFull
