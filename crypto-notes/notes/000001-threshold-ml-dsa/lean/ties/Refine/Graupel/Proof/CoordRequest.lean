import Refine.Graupel.Proof.Approve
import Refine.Graupel.Proof.CoordPrepare
/-! # The coordinator's request -/
noncomputable section
namespace Refine.Graupel.Coord
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
set_option maxRecDepth 20000
variable (C : Setting)
theorem attemptBytes_range {t : Task} {U : Finset Attempt} (h : ∀ a ∈ U, t.Has a) : attemptBytes U =
    ((List.range (7 * (t.extra + 1))).filter fun a => Fin.ofNat 56 a ∈ U).map fun a => .ofNat 256 (Fin.ofNat 56 a).val := by
  have e : U.sort = ((List.finRange 56).filter t.Has).filter (· ∈ U) := by
    rw [sort_eq_filter, List.filter_filter]
    exact List.filter_congr fun a _ => by by_cases ha : a ∈ U <;> simp [ha, h]
  rw [attemptBytes, e, filter_has]
  erw [sort_has]
  rw [List.filter_map, List.map_map]; rfl
/-- The flags of the unused attempts. -/
abbrev flags (t : Task) (U : Finset Attempt) : List Bool :=
  (List.range (7 * (t.extra + 1))).map fun a => decide (.ofNat 56 a ∈ U)
theorem flags_get {t : Task} (U : Finset Attempt) {k : ℕ} (h : k < (flags t U).length) :
    (flags t U)[k] = decide (.ofNat 56 k ∈ U) := by simp

theorem unused_spec (b : coordinator.Batch) (t : Task) (bodies : Bodies) (U : Finset Attempt) (h : C.Collected b t bodies U) :
    coordinator.Batch.impl.unused b ⦃ l => bytes l.val = attemptBytes U ⦄ := by
  obtain ⟨-, -, -, -, -, hU, hu⟩ := h
  have := t.extra.2; have := usize_big
  have hl : b.unused.val.length = 7 * (t.extra + 1) := by rw [hu]; simp
  unfold coordinator.Batch.impl.unused coordinator.Batch.impl.unused_loop
  refine index_loop _ (fun k out => out.val.length ≤ k ∧ bytes out.val =
    ((List.range k).filter fun a => Fin.ofNat 56 a ∈ U).map fun a => .ofNat 256 (Fin.ofNat 56 a).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hi hn ⟨el, e⟩
    have h1 : k.val < b.unused.val.length := by scalar_tac
    simp only [coordinator.Batch.impl.unused_loop.body, hn, bind_tc_ok]
    step as ⟨f, hf⟩
    have ef : f = decide (.ofNat 56 k.val ∈ U) := by rw [hf]; simp only [hu]; exact flags_get U _
    split <;> rename_i hb
    · step as ⟨i, hi'⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by rw [ho]; simp; omega, ?_⟩
      rw [ho, bytes_append, e, List.range_succ, List.filter_append, List.map_append, List.filter_cons_of_pos (ef ▸ hb)]
      have : byte i = Fin.ofNat 256 (Fin.ofNat 56 k.val).val :=
        Fin.ext (by simp only [byte_val, Fin.val_ofNat, hi', UScalar.cast_val_eq]; simp; omega)
      rw [List.filter_nil, List.map_singleton, ← this]; rfl
    · refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [e, List.range_succ, List.filter_append, List.filter_cons_of_neg (ef ▸ hb)]; simp
  · rintro it it' out hn ⟨-, e⟩
    simp only [coordinator.Batch.impl.unused_loop.body, hn, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [e, attemptBytes_range hU, show b.unused.len.val = _ from (vec_len_val _).trans hl]

theorem attempt_at {l : List U8} {I : Finset Attempt} (h : bytes l = attemptBytes I) {k : ℕ} (hk : k < l.length) :
    ∃ a ∈ I, place I a = k ∧ l[k].val = a.val := by
  obtain ⟨a, ha, rfl⟩ := exists_place (S := I) (k := k) (by rwa [← attemptBytes_length, ← h, bytes_length])
  refine ⟨a, ha, rfl, ?_⟩
  have := attemptBytes_place ha
  rw [← h, getElem!_pos _ _ (by rwa [bytes_length])] at this
  simpa [bytes] using this
theorem attempts_length {l : List U8} {I : Finset Attempt} (h : bytes l = attemptBytes I) : l.length = #I := by
  rw [← attemptBytes_length, ← h, bytes_length]
theorem card_attempts (I : Finset Attempt) : #I ≤ 56 := by simpa using I.card_le_univ

theorem request_loop0_spec (v : alloc.vec.Vec Bool) (l : Slice U8) (t : Task) (U I : Finset Attempt) (hv : v.val = flags t U)
    (hl : bytes l.val = attemptBytes I) (hI : ∀ a ∈ I, t.Has a) :
    coordinator.Batch.request_formatted_loop0 ⟨0#usize, l.len⟩ v l true ⦃ r => (r ↔ I ⊆ U) ⦄ := by
  unfold coordinator.Batch.request_formatted_loop0
  refine spec_mono (all_loop _ (fun k => ∀ a ∈ I, place I a = k → a ∈ U) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' good _ hi e
    simp only [coordinator.Batch.request_formatted_loop0.body, e, bind_tc_ok]
    obtain ⟨a, ha, hk, ea⟩ := attempt_at hl (k := k.val) (by scalar_tac)
    have : a.val < v.val.length := by rw [hv]; simpa [Task.Has] using hI a ha
    cases good
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · simp only [if_true]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have e1 : i1.val = a.val := by rw [hi1, U8.cast_Usize_val_eq, hi, ea]
      step as ⟨f, hf⟩
      refine ⟨_, rfl, ?_⟩
      have ef : f = decide (a ∈ U) := by rw [hf]; simp only [hv, e1]; rw [flags_get, ofNat_val]
      rw [ef, decide_eq_true_eq]
      exact ⟨fun h b hb e => place_inj hb ha (e.trans hk.symm) ▸ h, fun h => h a ha hk⟩
  · intro it it' good e
    simp [coordinator.Batch.request_formatted_loop0.body, e]
  · have := attempts_length hl
    rw [hr]
    exact ⟨fun h a ha => h.2 _ (by simp) (by have := place_lt ha; scalar_tac) a ha rfl, fun h => ⟨rfl, fun _ _ _ a ha _ => h ha⟩⟩

theorem request_loop1_spec (v : alloc.vec.Vec Bool) (l : Slice U8) (t : Task) (U I : Finset Attempt) (hv : v.val = flags t U)
    (hl : bytes l.val = attemptBytes I) (hI : ∀ a ∈ I, t.Has a) :
    coordinator.Batch.request_formatted_loop1 ⟨0#usize, l.len⟩ v l ⦃ r => r.val = flags t (U \ I) ⦄ := by
  have := t.extra.2
  unfold coordinator.Batch.request_formatted_loop1
  refine index_loop _ (fun k r => r.val = flags t (U \ {a ∈ I | place I a < k})) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · intro k it it' w hi e hw
    simp only [coordinator.Batch.request_formatted_loop1.body, e, bind_tc_ok]
    obtain ⟨a, ha, hk, ea⟩ := attempt_at hl (k := k.val) (by scalar_tac)
    have : a.val < w.val.length := by rw [hw]; simpa [Task.Has] using hI a ha
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = a.val := by rw [hi1, U8.cast_Usize_val_eq, hi, ea]
    step as ⟨f, back, hf, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, ← hk, filter_succ ha, hk]
    simp only [alloc.vec.Vec.set_val_eq, hw, e1]
    refine List.ext_getElem (by simp) fun n _ hn => ?_
    rw [List.getElem_set, flags_get, flags_get]
    simp only [List.length_map, List.length_range] at hn
    split <;> rename_i h
    · subst h; simp [ofNat_val]
    · have : Fin.ofNat 56 n ≠ a := fun e => h (by rw [← e, Fin.val_ofNat]; omega)
      simp only [mem_sdiff, mem_insert, this, false_or]
  · intro it it' w e hw
    simp only [coordinator.Batch.request_formatted_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hw, show l.len.val = #I by have := attempts_length hl; scalar_tac, filter_all]

theorem refusal_loop_spec (v : alloc.vec.Vec Bool) (l : Slice U8) (t : Task) (U I : Finset Attempt) (hv : v.val = flags t U)
    (hl : bytes l.val = attemptBytes I) (hI : ∀ a ∈ I, t.Has a) :
    coordinator.Batch.refusal_loop ⟨0#usize, l.len⟩ v l true ⦃ r => (r ↔ I ⊆ U) ⦄ := by
  have e : coordinator.Batch.refusal_loop = coordinator.Batch.request_formatted_loop0 := by
    funext it v l u; unfold coordinator.Batch.refusal_loop coordinator.Batch.request_formatted_loop0; rfl
  rw [e]; exact request_loop0_spec v l t U I hv hl hI

theorem request_formatted_spec (b : coordinator.Batch) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (l x : Slice U8)
    (h : C.Collected b t bodies unused) (hx : x.length + 64 ≤ Usize.max) :
    @coordinator.Batch.request_formatted C.X b l x ⦃ C.Asks b t bodies unused l (bytes x.val) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, hU, hu⟩ := h
  have := usize_big
  unfold coordinator.Batch.request_formatted
  refine spec_bind (valid_request_spec l _ t (by rw [vec_len_val, hu]; simp)) fun ok hok => ?_
  cases ok
  · refine (spec_ok _).2 ?_
    have hn := hok.not.1 (by simp)
    simp only [Setting.Asks]
    rw [if_neg fun ⟨I, a, b, c, _⟩ => hn ⟨I, a, b, c⟩]
    exact ⟨by trivial, fun I a b c => hn ⟨I, a, b, fun x hx => hU x (c hx)⟩⟩
  obtain ⟨I, hl, hne, hI⟩ := hok.1 rfl
  simp only [if_true]
  refine spec_bind (request_loop0_spec _ l t unused I hu hl hI) fun f hf => ?_
  cases f
  · refine (spec_ok _).2 ?_
    simp only [Setting.Asks]
    rw [if_pos ⟨I, hl, hne, hI, hf.not.1 (by simp)⟩] <;> trivial
  have hs := hf.1 rfl
  simp only [if_true]
  refine spec_bind (request_loop1_spec _ l t unused I hu hl hI) fun v hv => ?_
  refine spec_bind (mu_spec C _ _ h2 hx) fun mu hmu => ?_
  have := attempts_length hl; have := card_attempts I
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  have : r.val.length + l.val.length ≤ Usize.max := by rw [hr]; simp; omega
  step as ⟨r1, hr1⟩
  step as ⟨v1, hv1⟩
  refine ⟨I, hl, hne, hs, ⟨h1, h2, h3, h4, h5, fun a ha => hU a (mem_sdiff.1 ha).1, hv⟩, ?_, hv1, ?_, hmu⟩
  · trivial
  · rw [hr1, hr, bytes_append, hl, requestBytes, ofFn_fixed _ _ (by simp), to_slice_val]

theorem request_spec (b : coordinator.Batch) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (l context message : Slice U8)
    (h : C.Collected b t bodies unused) (hm : message.length + 321 ≤ Usize.max) :
    @coordinator.Batch.request C.X b l context message ⦃ out => if context.length ≤ 255 then
      C.Asks b t bodies unused l (formatted (bytes context.val) (bytes message.val)) out else out = .Err .Malformed ⦄ := by
  unfold coordinator.Batch.request
  step with formatted_spec context message hm as ⟨r, hr⟩
  by_cases hc : context.length ≤ 255
  · simp only [hc, if_true] at hr ⊢
    obtain ⟨f, rfl, hf⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    have : f.deref.length + 64 ≤ Usize.max := by
      rw [Slice.length, deref_val, ← bytes_length, hf]; simp [formatted]; scalar_tac
    refine spec_mono (request_formatted_spec C b t bodies unused l f.deref h this) fun out h => ?_
    rwa [deref_val, hf] at h
  · simp only [hc, if_false] at hr ⊢
    subst hr
    simp [branch_err, residual_err]

theorem request_key_file_spec (R : Bytes → Digest) (b : coordinator.Batch) (t : Task) (bodies : Bodies)
    (unused : Finset Attempt) (l report : Slice U8) (hR : Reports C.X R) (h : C.Collected b t bodies unused)
    (hr : report.length ≤ 2 ^ 24) : @coordinator.Batch.request_key_file C.X b l report ⦃
      C.Asks b t bodies unused l (255 :: List.ofFn (R (bytes report.val))) ⦄ := by
  unfold coordinator.Batch.request_key_file
  step with key_file_form_spec C R hR report hr as ⟨f, hf⟩
  have : f.deref.length + 64 ≤ Usize.max := by
    rw [Slice.length, deref_val, ← bytes_length, hf]; simp; have := usize_big; omega
  refine spec_mono (request_formatted_spec C b t bodies unused l f.deref h this) fun out h => ?_
  rwa [deref_val, hf] at h

theorem refusal_spec (b : coordinator.Batch) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (l context : Slice U8)
    (h : C.Collected b t bodies unused) : coordinator.Batch.refusal b l context ⦃ out =>
      out = if 255 < context.length ∨ ¬ ∃ I, bytes l.val = attemptBytes I ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a then some .Malformed
        else if ∃ I, bytes l.val = attemptBytes I ∧ I ⊆ unused then none else some .AttemptUsed ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, hU, hu⟩ := h
  unfold coordinator.Batch.refusal
  by_cases hc : 255 < context.length
  · rw [if_pos (by scalar_tac)]; simp [hc]
  rw [if_neg (by scalar_tac)]
  refine spec_bind (valid_request_spec l _ t (by rw [vec_len_val, hu]; simp)) fun ok hok => ?_
  cases ok
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    rw [if_pos (.inr (hok.not.1 (by simp)))]
  obtain ⟨I, hl, hne, hI⟩ := hok.1 rfl
  simp only [if_true]
  rw [if_neg (by rintro (h | h); exacts [hc h, h ⟨I, hl, hne, hI⟩])]
  refine spec_bind (refusal_loop_spec _ l t unused I hu hl hI) fun f hf => ?_
  cases f
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    rw [if_neg fun ⟨I', e, hs⟩ => (hf.not.1 (by simp)) (attemptBytes_inj (hl.symm.trans e) ▸ hs)]
  · simp only [if_true, spec_ok]
    rw [if_pos ⟨I, hl, hf.1 rfl⟩]
end Refine.Graupel.Coord
