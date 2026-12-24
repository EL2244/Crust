import Refine.MoulinUnaided.Proof.Consents
import Refine.MoulinUnaided.Proof.StoredCode
import Refine.MoulinUnaided.Proof.SignSteps
/-! # The mark of a share, and what a consent names -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

theorem framed_head {m : Bytes} (h : Framed m) (O : Calls) (G : Group) (order) : m ≠ G.keyFile O order := fun e => by
  obtain ⟨t, c, r, -, e', h⟩ := h
  have : t = 255 := (List.cons.inj (e'.symm.trans e)).1
  rcases h with h | ⟨h, -⟩ <;> exact absurd (this.symm.trans h) (by decide)
theorem consents : Consents := fun O => by
  refine ⟨fun b b' s y m x h => ?_, fun b b' mark y x h => ?_, fun S => ⟨?_, rfl, fun file i e => ?_⟩,
    Kept.file_names O, fun _ _ _ _ _ _ => ⟨fun _ _ _ => Kept.making_done, fun _ => Kept.join_done⟩⟩
  · unfold Batch.sign at h
    split at h
    · exact ⟨‹_ ∧ _›.2, ‹_ ∧ _›.1, framed_head ‹_ ∧ _›.1 O⟩
    · cases h
  · unfold Batch.signKeyFile at h
    split_ifs at h
    all_goals first | assumption | cases h
  · simp [Share.mark, markOf, Share.file, file_length, le_one]
  · simp only [Share.mark, markOf, le_one] at e
    obtain ⟨a, b⟩ := List.append_inj' e rfl
    exact ⟨(List.cons.inj a).2.symm, (congrArg Fin.val (List.cons.inj b).1).symm⟩
theorem admits : Admits := fun O => by
  have bind {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {b} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
    cases x
    · cases h
    · exact ⟨_, rfl, h⟩
  refine ⟨fun ε ω ready id S y fresh p z h => ?_, fun _ _ _ _ _ => Kept.receive_keeps, fun _ _ _ _ _ _ _ _ _ _ _ => Kept.step_keeps,
    fun b y => ⟨fun m h => if_pos ⟨h, rfl⟩, fun S p f i => ?_⟩⟩
  · unfold Batching.party at h
    obtain ⟨j, -, h⟩ := bind h
    obtain ⟨_, -, h⟩ := bind h
    obtain ⟨i, ei, h⟩ := bind h
    iterate 5 obtain ⟨_, -, h⟩ := bind h
    cases h
    unfold Job.place at ei
    split_ifs at ei with m
    cases ei
    refine ⟨⟨rfl, nofun, trivial⟩, ?_⟩
    show j.signers.getD (j.signers.idxOf S.index) 0 = _
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]
  · rw [Batch.signKeyFile, if_neg (not_not.2 p), if_pos (by rw [i, f]; rfl)]
theorem frames : Frames := by
  refine ⟨Kept.framed_fips, ?_, ?_, ?_, ?_, ?_, fun ε ω O id com fresh => ⟨fun h ready y => ?_, Kept.order_zero O id com fresh⟩⟩
  iterate 5 rw [framed_iff, strong_iff]; decide
  simp only [keygenParty, keygenCoordinator, check, if_neg h, err_bind, and_self]
variable [X : Ext] (w : Wide)
/-- C1 on the record of a consent to a move. -/
theorem consent_names (a : share.Consent) {s : Slice U8} {i : U8} {t : Array U8 64#usize} {f n h} (hs : bytes s.val = f) (hi : i.val = n)
    (ht : bytes t.val = h) : share.Consent.names a s i t =
      ok (if bytes a.sharing.val = f ∧ a.index.val = n ∧ bytes a.target.val = h then .Ok () else .Err .Task) := by
  subst hs hi ht
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (same_spec a.sharing.deref s)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec a.target.to_slice t.to_slice)
  have same : a.index.val = i.val ↔ a.index = i := ⟨UScalar.eq_of_val_eq, congrArg _⟩
  rw [deref_val] at hb
  rw [to_slice_val, to_slice_val] at hc
  unfold share.Consent.names
  simp only [eb, ec, Std.lift, bind_tc_ok, check_eq, bytes_inj, ← hb, ← hc, same]
  by_cases e : a.index = i <;> cases b <;> cases c <;> simp [e, check_eq]
theorem mark_tag_spec {i d} (h : IdentityIs i d) (y : Slice U8) :
    share.mark_tag i y ⦃ z => bytes z.val = (calls.prf d.hk (purpose "mark") [bytes y.val]).first 32 ⦄ := by
  have lab : bytes labels.MARK.val = purpose "mark" := by unfold labels.MARK; rw [toStr_bytes _ (by decide)]; decide
  unfold share.mark_tag
  simp only [secret_deref, secret_new, Std.lift, bind_tc_ok]
  refine spec_bind (answers.prf _ _ _) fun st hst => spec_bind (bytes_yields 32#usize hst) fun ⟨z, _⟩ ⟨hz, _⟩ => (spec_ok _).2 ?_
  rw [deref_val, h.2.1, lab, first_eq] at hz
  simpa [parts] using hz
theorem keeping {i d} (h : IdentityIs i d) : Keeping calls d.hk (share.Mark.write · i) (share.Mark.read i) := by
  have big := usize_big
  refine ⟨fun m hm => ?_, fun y => ?_⟩
  · unfold share.Mark.write
    refine spec_bind (to_vec_spec _) fun v hv => spec_bind (mark_tag_spec h _) fun z hz => ?_
    obtain ⟨u, eu, hu⟩ := whole_array (T := U8) (N := 32#usize) z
    simp only [secret_deref, eu, bind_tc_ok]
    have lu : u.val.length = 32 := by rw [hu]; simp
    refine spec_bind (extend_spec v u (by rw [hv, deref_val, lu]; omega)) fun r hr => spec_bind (ct.open_slice_spec _ _) fun _ _ => (spec_ok _).2 ?_
    rw [hr, bytes_append, hv, hu, hz, deref_val]; rfl
  · unfold share.Mark.read share.MARK share.MARK_TAG
    step as ⟨n, hn⟩
    refine either (fun c => ?_) fun c => (spec_ok _).2 (by rw [if_neg fun a => c (by have := a.1; scalar_tac)]; rfl)
    have l : y.val.length = 99 := by scalar_tac
    obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨67#usize⟩ y (by simp [l]))
    have hs : bytes s.val = (bytes y.val).take 67 := by rw [hs, ← bytes_take]; simp [List.slice]
    simp only [core.slice.index.Slice.index, es, bind_tc_ok]
    refine spec_bind (mark_tag_spec h s) fun z hz => ?_
    obtain ⟨u, eu, hu⟩ := whole_array (T := U8) (N := 32#usize) z
    simp only [secret_deref, eu, bind_tc_ok]
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by simp [l])) fun t ⟨ht, _⟩ => ?_
    have ht : bytes t.val = (bytes y.val).drop 67 := by rw [ht, ← bytes_drop]; simp
    refine spec_bind (same_spec _ _) fun b hb => ?_
    have key : b = true ↔ bytes y.val = tagged calls d.hk ((bytes y.val).take 67) := by
      rw [hb, ← bytes_inj, hu, hz, ht, hs, tagged]
      exact ⟨fun e => by rw [e, List.take_append_drop], fun e => List.append_cancel_left (e.symm.trans (List.take_append_drop ..).symm)⟩
    refine either (fun c => spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_
    · rw [if_pos ⟨l, key.1 c⟩, ← hs, ← hv]; rfl
    · rw [if_neg fun a => c (key.2 a.2)]; rfl
include w
theorem share_file {s S} (h : ShareIs s S) : share.Share.key_file s ⦃ y => bytes y.val = S.file calls ⦄ := by
  unfold share.Share.key_file
  exact spec_bind (com_numbers w h.2.1).2.2.2.1 fun o ho => spec_mono (key_file_spec h.1 o) fun y hy => by rw [hy, ho]; rfl
theorem mark_of {s S} (h : ShareIs s S) : share.Mark.of s ⦃ m => bytes m.bytes.val = S.mark calls ⦄ := by
  unfold share.Mark.of
  refine spec_bind (share_file w h) fun v hv => spec_bind (mark_bytes_spec _ _ ?_) fun u hu => (spec_ok _).2 ?_
  · rw [deref_val, ← bytes_length, hv]; exact (file_length ..).le
  · rw [hu, deref_val, hv, h.2.2.1]; rfl
theorem marked_spec {x st} (h : StepIs ShareIs x st) : share.marked x ⦃ y => StepIs Marked y st ⦄ := by
  cases x <;> cases st <;> simp only [StepIs] at h <;> unfold share.marked
  all_goals first | exact (spec_ok _).2 h | exact spec_bind (mark_of w h) fun m hm => (spec_ok _).2 ⟨h, hm⟩
theorem marks' : Marks := fun _ => by
  refine ⟨fun s S h => ⟨share_file w h, mark_of w h⟩, mark_fits, fun _ _ => keeping,
    fun E σ I => ⟨fun Is spec c h p st y hp => ?_, fun Is spec h p st y hp => ?_, fun Is c h p st y hp => ?_⟩⟩
  rotate_right
  · unfold keygen.Keygen.round
    refine spec_bind (h p st y hp) ?_
    rintro ⟨r, p'⟩ ⟨rfl, rfl⟩
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  all_goals
    first | unfold keygen.Keygen.round | unfold reshare.join.Join.round
    refine spec_bind (h p st y hp) ?_
    rintro ⟨r, p'⟩ ⟨h1, h2⟩
    generalize (Party.round calls spec st (bytes y.val)).1 = z at h1 ⊢
    cases r <;> cases z <;> simp only [Ends] at h1
    · exact spec_bind (marked_spec w h1) fun s hs => (spec_ok _).2 ⟨hs, h2⟩
    · exact (spec_ok _).2 ⟨h1, h2⟩
omit w in
theorem marks : Marks := fun w => marks' w w
end Refine.MoulinUnaided.Wire
