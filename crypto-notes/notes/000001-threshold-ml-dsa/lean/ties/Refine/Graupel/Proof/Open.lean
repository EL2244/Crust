import Refine.Graupel.Proof.Gated
import Refine.Graupel.Proof.Session
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Pick
/-! # Steps of a party: W1, and giving a session up -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

theorem dig_inj {a b : Str 64#usize} : dig a = dig b ↔ a = b :=
  (fixed_inj (by simp) (by simp)).trans ⟨Aeneas.Std.Array.ext _ _, congrArg _⟩
theorem ofFn_dig (a : Str 64#usize) : List.ofFn (dig a) = bytes a.val := ofFn_fixed 64 _ (by simp)
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem ofNat_val (a : Attempt) : Fin.ofNat 56 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.2)

/-- A request is the identifier in its first 64 bytes, and the attempts in the others. -/
theorem request_iff (x : List U8) (id : Str 64#usize) (I : Finset Attempt) : bytes x = requestBytes (dig id) I ↔
    x.take 64 = id.val ∧ bytes (x.drop 64) = attemptBytes I := by
  have hl : (bytes id.val).length = 64 := by simp
  rw [requestBytes, ofFn_dig]
  constructor
  · intro h
    exact ⟨bytes_inj.1 (by rw [bytes_take, h, List.take_left' hl]), by rw [bytes_drop, h, List.drop_left' hl]⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2, ← bytes_append, List.take_append_drop]

section
variable {t : Task} {kept : ByAttempt (Kept C.E)} {I : Finset Attempt}

theorem all_unused_spec (b : party.Batch C.Eng C.Blk C.Att) (l : Slice U8) (hl : bytes l.val = attemptBytes I)
    (hI : ∀ a ∈ I, t.Has a)
    (hu : b.used.val = (List.range (7 * (t.extra + 1))).map fun a => (kept (.ofNat 56 a)).isNone) :
    party.Batch.all_unused C.I b l ⦃ y => (y ↔ ∀ a ∈ I, (kept a).isSome) ⦄ := by
  have hlen : l.val.length = #I := by rw [← bytes_length, hl, attemptBytes_length]
  unfold party.Batch.all_unused party.Batch.all_unused_loop
  refine spec_mono (all_loop _ (fun k => ∀ a ∈ I, place I a = k → (kept a).isSome) _ _ _ (by simp) ?_ ?_) ?_
  · intro k it it' y _ hk hn
    have hk' : k.val < l.val.length := by scalar_tac
    obtain ⟨a, ha, hp, hav⟩ := listed_at hl hk'
    have hta : a.val < 7 * (t.extra + 1) := hI a ha
    have one : ∀ a' ∈ I, place I a' = k.val → a' = a := fun a' h' e => by
      have h1 := sort_place h'; rw [e, ← hp, sort_place ha] at h1; exact (Option.some.inj h1).symm
    simp only [party.Batch.all_unused_loop.body, hn, bind_tc_ok]
    change spec (if y = true then _ else _) _
    split
    · have hul : a.val < b.used.val.length := by simpa [hu] using hta
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      have hj' : j.val = a.val := by scalar_tac
      step as ⟨u, hu'⟩
      refine ⟨_, rfl, ?_⟩
      have : u = (kept a).isNone := by simp [hu', hu, hj']
      simp only [this, ‹y = true›, true_and]
      exact ⟨fun h a' h' e => by rw [one a' h' e]; simpa [Option.isSome_iff_ne_none] using h,
        fun h => by simpa [Option.isSome_iff_ne_none] using h a ha hp⟩
    · exact ⟨_, rfl, by simp [*]⟩
  · intro it it' y hn
    simp only [party.Batch.all_unused_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro y hy
    rw [hy]
    exact ⟨fun h a ha => h.2 _ (by simp) (by simpa [hlen] using place_lt ha) a ha rfl, fun h => ⟨rfl, fun _ _ _ a ha _ => h a ha⟩⟩

theorem vec_ne (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = .ok (decide (a.val ≠ b.val)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact key _ _ ‹_›
  · have : a.val ≠ b.val := fun h => ‹¬ _› (congrArg List.length h)
    simp [this]

theorem is_key_file_spec (a : party.Approval) :
    party.Approval.is_key_file a ⦃ y => (y ↔ (bytes a.formatted.val).head? = some 255) ⦄ := by
  unfold party.Approval.is_key_file
  have e : (bytes a.formatted.val).head? = a.formatted.val.head?.map byte := by simp [bytes, List.head?_map]
  rw [e]
  step as ⟨b, hb⟩
  split
  · have : a.formatted.val = [] := by simp_all
    simp [this]
  · have hne : a.formatted.val ≠ [] := by simp_all
    obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil hne
    step as ⟨y, hy⟩
    have : y = x := by simp [hy, h]
    subst this
    simp only [h, List.head?_cons, Option.map_some, Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl; rfl
    · intro hh; exact UScalar.eq_of_val_eq (by have := congrArg Fin.val hh; simpa using this)

theorem refusal_spec (b : party.Batch C.Eng C.Blk C.Att) (x : Slice U8) (a : party.Approval) {string view bodies}
    (hb : C.HoldsBatch b string t view bodies kept) : party.Batch.refusal C.I b x a ⦃ o => o =
      if x.val.take 64 ≠ b.id.val then some .WrongBatch
      else if dig a.key ≠ C.p.handle ∨ bytes a.signers.val ≠ numbers t.signers then some .NotApproved
      else if (bytes a.formatted.val).head? = some 255 ∧ C.file = [] then some .NotMarked
      else if (bytes a.formatted.val).head? = some 255 ∧ bytes a.formatted.val ≠ C.file then some .NotApproved
      else if ¬ (∃ I, bytes (x.val.drop 64) = attemptBytes I ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a) then
        some .Malformed
      else if ∀ I, bytes (x.val.drop 64) = attemptBytes I → ∀ a ∈ I, (kept a).isSome then none else some .AttemptUsed ⦄ := by
  obtain ⟨⟨⟨-, hS, -⟩, -, -, -, -, hid, -, -, -, -, -, -, hkf⟩, -, -, -, -, hu, -⟩ := hb
  have hul : b.used.len.val = 7 * (t.extra + 1) := by simp [hu]
  unfold party.Batch.refusal
  dsimp only
  split
  · have : x.val.take 64 ≠ b.id.val := fun h => by have := congrArg List.length h; simp at this; scalar_tac
    simp [this]
  have hx : 64 ≤ x.val.length := by scalar_tac
  step as ⟨y, hy⟩
  rw [full_index, bind_tc_ok, ne_of_eq _ (slice_eq _ _), bind_tc_ok]
  have hy' : y.val = x.val.take 64 := by simpa [List.slice] using hy
  by_cases h1 : x.val.take 64 = b.id.val
  swap; · simp [hy', h1]
  rw [array_ne, vec_ne]
  by_cases h2 : a.key = b.signer.key_id
  swap; · simp [hy', h1, h2, ← hid, dig_inj]
  by_cases h3 : a.signers.val = b.signer.task.signers.val
  swap; · simp [hy', h1, h2, h3, ← hS]
  simp only [hy', h1, h2, h3, hid, hS, to_slice_val, decide_true, Bool.not_true, ne_eq, not_true, decide_false, bind_tc_ok,
    Bool.false_eq_true, if_false, or_self]
  have tail : (do
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := 64#usize }
      let i1 := alloc.vec.Vec.len b.used
      let b7 ← session.valid_request s2 i1
      if b7 then do
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := 64#usize }
        let b8 ← party.Batch.all_unused C.I b s3
        if b8 then Result.ok none else Result.ok (some Abort.AttemptUsed)
      else Result.ok (some Abort.Malformed) : Result (Option Abort)) ⦃ o => o =
        if ¬ (∃ I, bytes (x.val.drop 64) = attemptBytes I ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a) then some .Malformed
        else if ∀ I, bytes (x.val.drop 64) = attemptBytes I → ∀ a ∈ I, (kept a).isSome then none else some .AttemptUsed ⦄ := by
    step as ⟨z, hz⟩
    step with valid_request_spec z b.used.len t hul as ⟨v, hv⟩
    rw [hz] at hv
    split
    swap; · simp only [spec_ok]; rw [if_pos (hv.not.1 ‹_›)]
    obtain ⟨I, hI, hne, hh⟩ := hv.1 ‹_›
    rw [if_neg (fun h => h ⟨I, hI, hne, hh⟩)]
    step as ⟨z', hz'⟩
    step with all_unused_spec C b z' (hz' ▸ hI) hh hu as ⟨w, hw⟩
    split
    · simp only [spec_ok]
      rw [if_pos fun I' hI' => attemptBytes_inj (hI.symm.trans hI') ▸ hw.1 ‹_›]
    · simp only [spec_ok]
      rw [if_neg fun h => ‹¬ w = true› (hw.2 (h I hI))]
  have kf : party.Approval.is_key_file a ⦃ y => (y ↔ (bytes a.formatted.val).head? = some 255) ⦄ := is_key_file_spec a
  step with kf as ⟨b3, hb3⟩
  by_cases hk : (bytes a.formatted.val).head? = some 255
  · rw [if_pos (hb3.2 hk)]
    step as ⟨b4, hb4⟩
    have ekf : b.signer.key_file.val = [] ↔ C.file = [] := by
      rw [← hkf, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, bytes_length]
    by_cases he : C.file = []
    · have : b4 = true := by simp_all
      rw [if_pos this]; simp [hk, he]
    · have : b4 = false := by simp_all
      rw [if_neg (by simp [this])]
      step with kf as ⟨b5, hb5⟩
      rw [if_pos (hb5.2 hk), vec_ne, bind_tc_ok]
      by_cases hf : a.formatted.val = b.signer.key_file.val
      · simp only [hf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        rw [if_neg (by simp [he]), if_neg (by simp only [hkf, not_true_eq_false, and_false, not_false_eq_true])]
        exact tail
      · simp only [hf, ne_eq, not_false_eq_true, decide_true, if_true, spec_ok]
        rw [if_neg (by simp [he]), if_pos ⟨hk, fun e => hf (bytes_inj.1 (e.trans hkf.symm))⟩]
  · rw [if_neg (by simpa [hb3] using hk), if_neg (by simp [hk]), if_neg (by simp [hk])]
    step with kf as ⟨b5, hb5⟩
    rw [if_neg (by simpa [hb5] using hk)]
    exact tail

theorem take_loop_spec (own : alloc.vec.Vec (party.Own C.Eng C.Blk C.Att)) (used : alloc.vec.Vec Bool) (l : Slice U8)
    (openers : zeroize.Zeroizing (alloc.vec.Vec U8)) {string : Seed} (h0 : openers.val.val = [])
    (hl : bytes l.val = attemptBytes I) (hI : ∀ a ∈ I, (kept a).isSome)
    (hu : used.val = (List.range (7 * (t.extra + 1))).map fun a => (kept (.ofNat 56 a)).isNone)
    (hk : ∀ a, ∀ v ∈ kept a, t.Has a ∧ C.HoldsOwn own.val string a v) :
    party.Batch.open_w_loop ⟨0#usize, l.len⟩ own used l openers ⦃ y =>
      y.1.val = (List.range (7 * (t.extra + 1))).map
        (fun a => (if Fin.ofNat 56 a ∈ I then none else kept (.ofNat 56 a)).isNone) ∧
      bytes y.2.val.val = row (entries fun a => (if a ∈ I then kept a else none).map (·.opener)) ⦄ := by
  have hc : #I ≤ 56 := by simpa using I.card_le_univ
  have hlen : l.val.length = #I := by rw [← bytes_length, hl, attemptBytes_length]
  have := usize_big
  rw [entries_eq_sort (S := I) fun a ha => by simp [ha]]
  unfold party.Batch.open_w_loop
  refine index_loop _ (fun k y => y.1.val = (List.range (7 * (t.extra + 1))).map (fun a =>
      (if Fin.ofNat 56 a ∈ I.sort.take k then none else kept (.ofNat 56 a)).isNone) ∧
    bytes y.2.val.val = row ((I.sort.take k).filterMap fun a => (if a ∈ I then kept a else none).map (·.opener)))
    _ _ _ _ (by simp) ⟨by simp [hu], by simp [h0, row]⟩ ?_ ?_
  · rintro k it it' ⟨u, o⟩ hlt hn ⟨h1, h2⟩
    have hk' : k.val < l.val.length := by scalar_tac
    obtain ⟨a, ha, hp, hav⟩ := listed_at hl hk'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hI a ha)
    obtain ⟨hta, e, he, -, hop, -⟩ := hk a v hv
    have hta : a.val < 7 * (t.extra + 1) := hta
    obtain ⟨hlt', he'⟩ := List.getElem?_eq_some_iff.1 he
    have hul : a.val < u.val.length := by simpa [h1] using hta
    have hel : e.opener.val.val.length = 48 := by simpa using congrArg List.length hop
    have hol : o.val.val.length ≤ 48 * k.val := by
      rw [← bytes_length, h2]; exact (row_filterMap_length_le _ _).trans (by simp only [List.length_take]; omega)
    simp only [party.Batch.open_w_loop.body, hn, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    have hj' : j.val = a.val := by scalar_tac
    step as ⟨_, back, _, hback⟩
    step as ⟨e', he2⟩
    have : e' = e := by rw [he2, ← he']; simp [hj']
    subst this
    have hfit : o.val.val.length + e'.opener.val.deref.val.length ≤ Usize.max := by
      rw [deref_val]; omega
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, h1, hj', ← hp, sort_take_succ ha]
      refine List.ext_getElem (by simp) fun n h3 h4 => ?_
      have hn56 : n < 56 := by simp at h4; omega
      by_cases hna : a.val = n
      · subst hna; simp
      · have : Fin.ofNat 56 n ≠ a := fun h => hna (by rw [← h]; exact Nat.mod_eq_of_lt hn56)
        simp only [List.getElem_set_ne hna, List.getElem_map, List.getElem_range, List.mem_append, List.mem_singleton, this,
          or_false]
    · simp only [ho', bytes_append, h2, ← hp, sort_take_succ ha, List.filterMap_append, row_append]
      simp [-List.ofFn_succ, ha, hv, row_single, hop]
  · rintro it it' ⟨u, o⟩ hn ⟨h1, h2⟩
    simp only [party.Batch.open_w_loop.body, hn, bind_tc_ok]
    rw [List.take_of_length_le (by simp [hlen])] at h1 h2
    exact ⟨_, rfl, by simpa using h1, h2⟩
end

theorem value_gated (S : Finset Party) (view : Digest) (o : ByAttempt Opener) :
    value (answers C.O C.F C.p.keys) 0 (gated C.p S view o) = (fun a => (o a).map fun v => _root_.Graupel.xor v
      (C.O (.gate view C.p.id ((entries (C.gates S view fun _ => C.p.id)).foldl _root_.Graupel.xor 0) a)),
      C.gates S view id) := by
  have gates (f : Party → Party) : value (answers C.O C.F C.p.keys) 0 (forEach (fun j => if j ∈ S.erase C.p.id then
      some () else none) fun j _ => call (Call.prf j (.gate (min C.p.id j) (max C.p.id j) view (f j)))) =
      C.gates S view f := by
    rw [value_forEach]; funext j; unfold Setting.gates; split <;> rfl
  unfold gated
  rw [value_bind, gates, value_bind, gates, value_map, value_forEach]
  rfl

/-- W1 in the model. -/
theorem step_sign (hs : s.secrets = C.p) {t view bodies kept rid} (hr : s.run r = .idle)
    (hb : s.batch rid = some (.ready t view bodies kept)) (S : Finset Party) (I : Finset Attempt) (msg : Bytes) :
    C.step s r (.sign S rid I msg) = if S = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then
      let μ := take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ msg)))
      let view' := C.F.hash (.request view I μ)
      let taken a := if a ∈ I then kept a else none
      (.openers view' (fun a => ((taken a).map (·.opener)).map fun v => _root_.Graupel.xor v (C.O (.gate view' C.p.id
          ((entries (C.gates t.signers view' fun _ => C.p.id)).foldl _root_.Graupel.xor 0) a))) (C.gates t.signers view' id),
        (s.put r (.opened t rid view' μ bodies taken)).store rid (.ready t view bodies fun a => if a ∈ I then none else kept a))
    else (.refused, s) := by
  obtain ⟨p, run, batch⟩ := s
  obtain rfl : p = C.p := hs
  simp only at hr hb
  simp only [Setting.step, _root_.Graupel.step, hr, hb, value_ite, value_pure, value_bind, value_digest, value_hash,
    value_gated]

theorem opensW (hs : s.secrets = C.p) : C.OpensW s r := by
  intro b x a t view bodies kept hr hb hR hm Fits
  rw [hb] at hR
  obtain ⟨string, b₀, hB, hcl, eb⟩ := hR
  have eref : party.Batch.refusal C.I b₀ x a = party.Batch.refusal C.I b x a := by rw [eb]; split <;> rfl
  have eid : b₀.id = b.id := by rw [eb]; split <;> rfl
  have href := refusal_spec C b₀ x a hB
  rw [eref, eid] at href
  constructor
  · rintro S I ⟨h1, h2, h3, h4⟩ y
    obtain ⟨h0, h1⟩ := (request_iff _ _ _).1 h1
    have hy : y = _ := step_sign C s r hs hr hb S I _
    have only_I : ∀ I', bytes (x.val.drop 64) = attemptBytes I' → I' = I := fun I' h => attemptBytes_inj (h.symm.trans h1)
    unfold party.Batch.open_w
    step with href as ⟨o, ho⟩
    rw [if_neg (not_not.2 h0)] at ho
    by_cases hS : S = t.signers
    swap
    · rw [if_pos (.inr (h3 ▸ fun h => hS (numbers_inj h)))] at ho
      simp [ho, hy, hS]
    subst hS
    rw [if_neg (by simp [h2, h3])] at ho
    have hkf : (bytes a.formatted.val).head? = some 255 → bytes a.formatted.val = C.file := h4
    rw [if_neg (fun ⟨e1, e2⟩ => by have := hkf e1; rw [e2] at this; simp [this] at e1),
      if_neg (fun ⟨e1, e2⟩ => e2 (hkf e1))] at ho
    by_cases hI : I.Nonempty ∧ ∀ a ∈ I, t.Has a
    swap
    · rw [if_pos (fun ⟨I', e, h⟩ => hI (only_I I' e ▸ h))] at ho
      have : ¬ (I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome) := fun h => hI ⟨h.1, fun a ha => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.2 a ha); exact (hB.2.2.2.2.2.2.1 a v hv).1⟩
      simp only [ho, spec_ok, hy, true_and, if_neg this, ne_eq, not_true, if_false, if_neg hI]
    rw [if_neg (fun h => h ⟨I, h1, hI⟩)] at ho
    by_cases hk : ∀ a ∈ I, (kept a).isSome
    swap
    · rw [if_neg fun h => hk (h I h1)] at ho
      simp only [ho, spec_ok, hy, true_and, if_neg (fun h : _ ∧ _ => hk h.2), ne_eq, not_true, if_false, if_pos hI]
    rw [if_pos fun I' e => only_I I' e ▸ hk] at ho
    rw [if_pos ⟨rfl, hI.1, hk⟩] at hy
    rw [if_neg fun h => by obtain ⟨a, ha⟩ := hI.1; simpa [h a] using hk a ha] at eb
    subst eb
    obtain ⟨hsg, hoff, hview, hsh, hown, hu, hkept, hpub⟩ := hB
    have hx : 64 ≤ x.val.length := by have := congrArg List.length h0; simp at this; omega
    have hc : #I ≤ 56 := by simpa using I.card_le_univ
    have := usize_big
    have hO : commit.OPENER.val = 48 := by simp [commit.OPENER]
    simp only [ho]
    step as ⟨l, hl⟩
    rw [← hl] at h1
    have hlen : l.val.length = #I := by rw [← bytes_length, h1, attemptBytes_length]
    have hMl : a.formatted.deref.length + 64 ≤ Usize.max := by
      simp only [Slice.length, deref_val, alloc.vec.Vec.length] at *; omega
    step with mu_spec C b.signer.key a.formatted.deref hsg.2.2.2.2.1 hMl as ⟨μ, hμ⟩
    rw [deref_val] at hμ
    step as ⟨n, hn⟩
    step as ⟨z, hz⟩
    step with take_loop_spec C b.own b.used l z (by rw [hz]; rfl) h1 hk hu hkept as ⟨u, op, hu', hop⟩
    simp only [hash.opening_view]
    step with C.hashes.opening_view b.view l μ I h1 as ⟨v, hv⟩
    rw [hview, hμ] at hv
    have on : On (· ∈ I) fun a => (if a ∈ I then kept a else none).map (·.opener) := fun a => by
      by_cases h : a ∈ I <;> simp [h, hk]
    step as ⟨op', hop'⟩
    step with gated_spec C b.signer v l op'.deref t string I _ hsg h1 on (by rw [deref_val, hop', hop]) as ⟨m, hm'⟩
    step as ⟨l', hl'⟩
    have sup : support (fun a => if a ∈ I then kept a else none) = I :=
      support_of_on fun a => by by_cases h : a ∈ I <;> simp [h, hk]
    simp only [] at hy
    rw [← hv] at hy
    simp only [hy, reply, State.put, State.store, Function.update_self, Setting.Requested, hm', true_and, sup]
    refine ⟨string, ⟨hsg, hoff, hview, hsh, hown, hu', fun a v h => ?_, hpub⟩, hμ, hI.1, hl' ▸ h1,
      by rw [hop, entries_map], fun a v h => ?_, fun a ht h1 h2 => ?_⟩
    · by_cases ha : a ∈ I
      · simp [ha] at h
      · exact hkept a v (by simpa [ha] using h)
    · by_cases ha : a ∈ I
      · have := hkept a v (by simpa [ha] using h)
        exact ⟨this.1, if_pos ha, this.2⟩
      · simp [ha] at h
    · by_cases ha : a ∈ I
      · exact (h2 (by simpa [ha] using hk a ha)).elim
      · exact hcl a ht (by simpa [ha] using h1) id
  · intro hno
    unfold party.Batch.open_w
    step with href as ⟨o, ho⟩
    by_cases h0 : x.val.take 64 ≠ b.id.val
    · simp [ho, h0]
    rw [if_neg h0] at ho ⊢
    by_cases h1 : dig a.key ≠ C.p.handle ∨ bytes a.signers.val ≠ numbers t.signers
    · rw [if_pos h1] at ho ⊢; simp [ho]
    rw [if_neg h1] at ho ⊢
    by_cases h5 : (bytes a.formatted.val).head? = some 255 ∧ C.file = []
    · rw [if_pos h5] at ho ⊢; simp [ho]
    rw [if_neg h5] at ho ⊢
    by_cases h6 : (bytes a.formatted.val).head? = some 255 ∧ bytes a.formatted.val ≠ C.file
    · rw [if_pos h6] at ho ⊢; simp [ho]
    rw [if_neg h6] at ho ⊢
    rw [if_pos] at ho
    · simp [ho]
    · rintro ⟨I, hI, -⟩
      rw [not_or, not_not, not_not] at h1
      exact hno t.signers I ⟨(request_iff _ _ _).2 ⟨not_not.1 h0, hI⟩, h1.1, h1.2, fun e => not_not.1 fun ne => h6 ⟨e, ne⟩⟩

theorem abandons (_ : s.secrets = C.p) : C.Abandons s r := abandons' C s r
theorem refusesTable : C.RefusesTable := refusesTable' C
end Refine.Graupel
