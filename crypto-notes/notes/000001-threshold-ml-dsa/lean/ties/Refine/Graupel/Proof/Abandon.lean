import Refine.Graupel.Proof.Wipe
/-! # Giving up a session, and refusing another table -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

/-- Each byte of a list of attempts names an attempt of the set, at its place. -/
theorem listed_at {l : List U8} {I : Finset Attempt} (h : bytes l = attemptBytes I) {k : ℕ} (hk : k < l.length) :
    ∃ a ∈ I, place I a = k ∧ l[k].val = a.val := by
  have hl : l.length = #I := by rw [← bytes_length, h, attemptBytes_length]
  obtain ⟨a, ha, e⟩ := exists_place (S := I) (k := k) (hl ▸ hk)
  have := attemptBytes_place ha
  rw [← h, e] at this
  exact ⟨a, ha, e, by simpa [bytes, hk] using this⟩

/-- An entry of a list that carries its places is an entry of the list at that place. -/
theorem mem_entries_map {β : Type} {n : ℕ} {L : Fin n → Option β} {v : Fin n × β}
    (h : v ∈ entries fun a => (L a).map (a, ·)) : L v.1 = some v.2 := by
  simp only [entries, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨a, -, x, hx, rfl⟩ := h
  exact hx

/-- An attempt at place k or later is the one at place k, or lies later. -/
theorem later_or {I : Finset Attempt} {a a' : Attempt} {k : ℕ} (ha : a ∈ I) (ha' : a' ∈ I) (e : place I a = k)
    (h : k ≤ place I a') : k + 1 ≤ place I a' ∨ a' = a := by
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr (Option.some.inj ((sort_place ha').symm.trans (by rw [← h, ← e]; exact sort_place ha)))

/-- Each live attempt has an entry in the list of a session. -/
theorem live_listed {l : List party.Live} {live : ByAttempt (Kept C.E × Pick)}
    (h : List.Forall₂ (fun y (v : Attempt × Kept C.E × Pick) => C.HoldsLive y v.1 v.2) l (entries fun a => (live a).map (a, ·)))
    (a : Attempt) (ha : (live a).isSome) : ∃ y ∈ l.drop 0, y.number.val = a.val := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ha
  have m : (a, k) ∈ entries fun a => (live a).map (a, ·) := List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [hk]; rfl⟩
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem m
  have := List.Forall₂.get h (h.length_eq ▸ hn) hn
  simp only [List.get_eq_getElem, e] at this
  exact ⟨_, List.getElem_mem _, this.1⟩

/-- An attempt listed from place k on is the one at place k, or is listed later. -/
theorem listed_or {l : List party.Live} {k : ℕ} (hk : k < l.length) {a a' : Attempt} (e : l[k].number.val = a.val)
    (h : ∃ y ∈ l.drop k, y.number.val = a'.val) : (∃ y ∈ l.drop (k + 1), y.number.val = a'.val) ∨ a' = a := by
  obtain ⟨y, hy, ey⟩ := h
  rw [List.drop_eq_getElem_cons hk, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact .inr (Fin.ext (ey.symm.trans e))
  · exact .inl ⟨y, hy, ey⟩

theorem wipe_holds (b : party.Batch C.Eng C.Blk C.Att) (i : Usize) {string : Seed} {t : Task} {view : Digest}
    {bodies : Bodies} {kept : ByAttempt (Kept C.E)} (a : Attempt) (h : C.HoldsBatch b string t view bodies kept)
    (hi : i.val = a.val) (ht : t.Has a) (hk : kept a = none) : party.Batch.wipe C.I b i ⦃ b' =>
      C.HoldsBatch b' string t view bodies kept ∧ b'.id = b.id ∧ b'.signer = b.signer ∧
      (∀ j, j ≠ a.val → b'.own.val[j]? = b.own.val[j]?) ∧
      ∃ o ∈ b'.own.val[a.val]?, o.y.val.val = [] ∧ o.opener.val.val = [] ⦄ := by
  have hl : i.val < b.own.length := by rw [hi, alloc.vec.Vec.length, h.2.2.2.2.1]; exact ht
  obtain ⟨b', eb, e⟩ := spec_imp_exists (wipe_spec C b i hl)
  have empty := wipe_empties C b i hl
  rw [eb, spec_ok] at empty ⊢
  refine ⟨h.wipe C e fun a' h' => ?_, e.2.2.1, e.1, hi ▸ e.2.2.2.2.2.2.2, hi ▸ empty⟩
  rw [show a' = a from Fin.ext (h'.trans hi)]; exact hk

theorem abandon_requested (st : party.WOpened C.Eng C.Blk C.Att) {string : Seed} {t : Task} {view : Digest}
    {bodies : Bodies} {kept taken : ByAttempt (Kept C.E)} (hB : C.HoldsBatch st.batch string t view bodies kept)
    (ha : bytes st.attempts.val = attemptBytes (support taken)) (hk : ∀ a, ∀ v ∈ taken a, t.Has a ∧ kept a = none)
    (hc : C.Cleared st.batch.own.val t kept fun a => (taken a).isSome) :
    party.WOpened.abandon C.I st ⦃ b => b.id = st.batch.id ∧ C.Ready b (some (.ready t view bodies kept)) ⦄ := by
  have : party.WOpened.abandon_loop C.I ⟨0#usize, st.attempts.len⟩ st ⦃ w =>
      w.batch.id = st.batch.id ∧ C.HoldsBatch w.batch string t view bodies kept ∧
      C.Cleared w.batch.own.val t kept fun _ => False ⦄ := by
    unfold party.WOpened.abandon_loop
    refine index_loop _ (fun k w => w.attempts = st.attempts ∧ w.batch.id = st.batch.id ∧
      C.HoldsBatch w.batch string t view bodies kept ∧
      C.Cleared w.batch.own.val t kept fun a => a ∈ support taken ∧ k ≤ place (support taken) a) _ _ _ _ (by simp)
      ⟨rfl, rfl, hB, hc.mono fun a h => ⟨by simpa [support] using h, by simp⟩⟩ ?_ ?_
    · rintro k it it' w hlt hn ⟨e1, e2, hw, hcl⟩
      have hk' : k.val < w.attempts.val.length := by rw [e1]; scalar_tac
      obtain ⟨a, ham, hap, hav⟩ := listed_at (e1 ▸ ha) hk'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ham).2
      simp only [party.WOpened.abandon_loop.body, party.WOpened.wipe, hn, bind_tc_ok, bind_assoc]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with wipe_holds C w.batch j a hw (by scalar_tac) (hk a v hv).1 (hk a v hv).2 as ⟨b, h1, h2, _, h3, o, h4, h5, h9⟩
      refine ⟨_, rfl, e1, h2.trans e2, h1, hcl.wipe h3 ⟨o, h4, h5, h9⟩ fun a' h => ?_⟩
      exact (later_or ham h.1 hap h.2).imp_left fun g => ⟨h.1, g⟩
    · rintro it it' w hn ⟨-, e2, hw, hcl⟩
      simp only [party.WOpened.abandon_loop.body, hn, bind_tc_ok]
      refine ⟨_, rfl, e2, hw, hcl.mono fun a h => ?_⟩
      have hl : st.attempts.val.length = #(support taken) := by rw [← bytes_length, ha, attemptBytes_length]
      have h1 := place_lt h.1
      have h2 := h.2
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h2
      omega
  unfold party.WOpened.abandon
  step with this as ⟨w, h1, h2, h3⟩
  exact spec_mono (rest_spec C w.batch h2 h3) fun b e => ⟨e.1.trans h1, e.2⟩

theorem abandon_told (st : party.StatisticShared C.Eng C.Blk C.Att) {string : Seed} {t : Task} {view : Digest}
    {bodies : Bodies} {kept : ByAttempt (Kept C.E)} (hB : C.HoldsBatch st.batch string t view bodies kept)
    (hk : ∀ y ∈ st.live.val, ∃ a : Attempt, y.number.val = a.val ∧ t.Has a ∧ kept a = none)
    (hc : C.Cleared st.batch.own.val t kept fun a => ∃ y ∈ st.live.val.drop 0, y.number.val = a.val) :
    party.StatisticShared.abandon C.I st ⦃ b => b.id = st.batch.id ∧ C.Ready b (some (.ready t view bodies kept)) ⦄ := by
  have : party.StatisticShared.abandon_loop C.I ⟨0#usize, st.live.len⟩ st.batch st.live ⦃ b =>
      b.id = st.batch.id ∧ C.HoldsBatch b string t view bodies kept ∧ C.Cleared b.own.val t kept fun _ => False ⦄ := by
    unfold party.StatisticShared.abandon_loop
    refine index_loop _ (fun k b => b.id = st.batch.id ∧ C.HoldsBatch b string t view bodies kept ∧
      C.Cleared b.own.val t kept fun a => ∃ y ∈ st.live.val.drop k, y.number.val = a.val) _ _ _ _ (by simp) ⟨rfl, hB, hc⟩ ?_ ?_
    · rintro k it it' b hlt hn ⟨e, hb, hcl⟩
      simp only [party.StatisticShared.abandon_loop.body, hn, bind_tc_ok]
      step as ⟨y, hy⟩
      obtain ⟨a, h1, h2, h3⟩ := hk y (hy ▸ List.getElem_mem _)
      step with wipe_holds C b y.number a hb h1 h2 h3 as ⟨b', h4, h5, _, h6, o, h7, h8, h9⟩
      exact ⟨_, rfl, h5.trans e, h4, hcl.wipe h6 ⟨o, h7, h8, h9⟩ fun a' h => listed_or (by scalar_tac) (hy ▸ h1) h⟩
    · rintro it it' b hn ⟨e, hb, hcl⟩
      simp only [party.StatisticShared.abandon_loop.body, hn, bind_tc_ok]
      exact ⟨_, rfl, e, hb, hcl.mono fun a h => by simp at h⟩
  unfold party.StatisticShared.abandon
  step with this as ⟨w, h1, h2, h3⟩
  exact spec_mono (rest_spec C w h2 h3) fun b e => ⟨e.1.trans h1, e.2⟩

theorem abandons' : C.Abandons s r := by
  constructor
  · intro st rid h
    unfold Setting.Requested at h
    split at h
    · rename_i hb
      obtain ⟨rfl, rfl, string, hB, -, -, -, -, ha, -, htk, hc⟩ := h
      rw [hb]
      exact abandon_requested C st hB ha (fun a v hv => ⟨(htk a v hv).1, (htk a v hv).2.1⟩) hc
    · exact h.elim
  · intro st rid h
    unfold Setting.Told at h
    split at h
    · rename_i hb
      obtain ⟨rfl, string, hB, -, -, hl, htk, hc⟩ := h
      rw [hb]
      refine abandon_told C st hB (fun y hy => ?_) (hc.mono (live_listed C hl))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have hk' := hl.length_eq ▸ hk
      have h1 := List.Forall₂.get hl hk hk'
      have h2 := htk _ _ (mem_entries_map (List.getElem_mem hk'))
      exact ⟨_, h1.1, h2.1, h2.2.1⟩
    · exact h.elim

theorem refusesTable' : C.RefusesTable := by
  intro tb x
  refine ⟨fun st h => ?_, fun st h => ?_, fun st h => ?_⟩
  · unfold party.CoinOpened.commit_nonces
    step as ⟨o, ho⟩
    simp [ho, h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · unfold party.WOpened.share_statistic
    step as ⟨o, ho⟩
    simp [ho, h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · unfold party.StatisticShared.respond
    step as ⟨o, ho⟩
    simp [ho, h, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Refine.Graupel
