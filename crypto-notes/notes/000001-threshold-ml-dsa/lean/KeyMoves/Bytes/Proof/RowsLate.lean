import KeyMoves.Bytes.Proof.RowsKit

/-! # Bytes and symbols: rounds 4 to 10 of a resharing -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)
set_option linter.unusedSimpArgs false

theorem step_combine (p n c) : X.StepOk C i (.combine p n c) := StepOk.untested rfl fun k u u₁ s s' tr b₀ ev st base le mode => ⟨fun _ _ => False, by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, combine, KeyMoves.combine, val_bind, val_guard, val_pure]
  refine Done.bind (rowsRun_sim base.rel base.fine) ?_
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n₂ ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  refine Done.bind (Sim.guard (by simp [fl.me, v3, Frame.at])) ?_
  rintro u₃ _ _ - n₃ -
  have l₃ := (n₂.trans n₃).le
  refine Done.given (hash_gives (w' := .coins r'.th c) fun b l f => by simp only [Book.word, fl.th (by omega) b (l₃.trans l) f]) fun u₄ n₄ q => .of (.pure ?_)
  have n := (n₂.trans n₃).trans n₄
  exact post_run rfl base n (by simp [fl.me, v2, v4, Frame.at]) (.some (rows_next (lv.rel.up n.le) n.fine (by omega) rows (by omega) (stays_name q n.wf.fit)
    (fl.seals.up n.le) ⟨v2, v3, v4, rfl, v6, v7, v8⟩))⟩

theorem step_commit (p n c x) : X.StepOk C i (.commit p n c x) := StepOk.untested rfl fun k u u₁ s s' tr b₀ ev st base le mode => ⟨fun _ _ => False, by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, commit, KeyMoves.commit, val_bind, val_guard, val_pure]
  refine Done.bind (rowsRun_sim base.rel base.fine) ?_
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n₂ ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  refine Done.bind (Sim.guard (by simp [fl.sets, Frame.at])) ?_
  rintro u₃ _ _ - n₃ -
  refine Done.bind (Sim.guard (by simp [fl.me, v2, v4, v5, Frame.at])) ?_
  rintro u₄ _ _ - n₄ -
  have n := (n₂.trans n₃).trans n₄
  refine Done.given (hash_gives (w' := .combs r'.th c (listed r'.sets.2 x)) fun b l f => by simp only [Book.word, fl.th (by omega) b (n.le.trans l) f, fl.sets])
    fun u₅ n₅ q => ?_
  replace n := n.trans n₅
  have run := rows_next (step := 7) (rows := listed (least (new.f + 1) r.sets.2) x) (rows' := listed (least ((X.G.com new).f + 1) r'.sets.2) x) (lv.rel.up n.le) n.fine (by omega) rows (by omega) (stays_name q n.wf.fit)
    (fl.seals.up n.le) ⟨v2, v3, v4, v5, by simp [fl.sets], v7, v8⟩
  exact done_tags rfl base n run (by simp) (entries_eq (congrArg (List.map _) fl.others) all_empty) rfl (.some run)⟩

theorem step_confirm (p n) : X.StepOk C i (.confirm p n) := StepOk.untested rfl fun k u u₁ s s' tr b₀ ev st base le mode => ⟨fun _ _ => False, by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, confirm, KeyMoves.confirm, val_bind, val_pure]
  refine Done.bind (rowsRun_sim base.rel base.fine) ?_
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n₂ ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  dsimp only at *
  exact done_tags rfl base n₂ (lv.rel.up n₂.le) (by omega) (entries_eq (by rw [fl.sets, fl.values.2.2.2.2.2.2.2]) (by simp)) rfl .none⟩


theorem step_openShare (p n) : X.StepOk C i (.openShare p n) := StepOk.heeding rfl fun k u s s' tr b₀ ev st => by
  refine and_assoc.1 ⟨tied_on st.base fun r r' h fl fine => ⟨?_, ?_⟩, fun u₁ base le mode pr => ⟨fun _ _ => False, ?_⟩⟩
  · exact heed_any (r' := r') h fine st.base.fine (entries_eq (by simp [fl.others, fl.sets]) all_empty) fun z => by simp [others_nil z]
  · have := cast_length fine
    exact heed_length.trans (by simp only [List.length_map, List.length_append, veil_others, veil_sets]; omega)
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, openShare, KeyMoves.openShare, val_bind, val_guard, val_pure] at pr ⊢
  refine done_eq ite_bind (Done.bind (rowsRun_sim base.rel base.fine) ?_)
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  simp only [heeds, veil_runs, lv.run', Option.map_some, Option.elim_some, heed_veil, veil_others, veil_sets] at pr ⊢
  refine done_eq (ite_guard _ _ Iff.rfl) (Done.bind (Sim.guard (by simp [fl.me, fl.sets, v1, v2, v7, Frame.at])) ?_)
  rintro u₃ _ _ - n₃ -
  replace n := n.trans n₃
  refine Done.bind ((hears_sim (g := (·, .empty)) (g' := (·, .empty)) (s' := s') (lv.rel.up n.le) (lives_fine lv base) (by omega) (entries_plain all_empty)
    (by simpa only [n.signed, fl.others, fl.sets] using pr) nofun).cond (by simp only [n.signed, fl.others, fl.sets])) ?_
  rintro u₄ _ _ - n₄ -
  replace n := n.trans n₄
  exact done_tags rfl base n (lv.rel.up n.le) (by omega) (entries_eq (by simp [fl.others, v1, v2, Frame.at]) all_vec) (by rw [v1, v2])
    (.some (rows_next (lv.rel.up n.le) n.fine (by omega) rows (by omega) ((fl.th (by omega)).up n.le) (fl.seals.up n.le) ⟨v2, v3, v4, v5, v6, v7, v8⟩))

theorem step_echoShare (p n c) : X.StepOk C i (.echoShare p n c) := StepOk.heeding rfl fun k u s s' tr b₀ ev st => by
  refine and_assoc.1 ⟨tied_on st.base fun r r' h fl fine => ⟨?_, ?_⟩, fun u₁ base le mode pr => ⟨fun _ _ => False, ?_⟩⟩
  · exact heed_any (r' := r') h fine st.base.fine (entries_eq (by simp [fl.others]) all_vec) fun z => by simp [others_nil z]
  · have := cast_length fine
    exact heed_length.trans (by simp only [List.length_map, veil_others]; omega)
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, echoShare, KeyMoves.echoShare, val_bind, val_guard, val_pure] at pr ⊢
  refine done_eq ite_bind (Done.bind (rowsRun_sim base.rel base.fine) ?_)
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  simp only [heeds, veil_runs, lv.run', Option.map_some, Option.elim_some, heed_veil, veil_others, veil_sets] at pr ⊢
  refine done_eq (ite_guard _ _ and_assoc.symm) (Done.bind (Sim.guard (by simp [fl.me, fl.sets, v1, v2, v7, Frame.at])) ?_)
  rintro u₃ _ _ - n₃ -
  replace n := n.trans n₃
  refine Done.bind ((hears_sim (g := fun l => (l, .vec (poly c ((F.at p).pt l.index)))) (g' := fun l => (l, .vec (poly c ((F.at p).pt l.index)))) (s' := s') (lv.rel.up n.le) (lives_fine lv base) (by omega) (entries_plain all_vec)
    (by simpa only [n.signed, fl.others, Scene.D_at, Frame.at] using pr) nofun).cond (by simp only [n.signed, fl.others, Scene.D_at, Frame.at])) ?_
  rintro u₄ _ _ - n₄ -
  replace n := n.trans n₄
  exact done_tags rfl base n (lv.rel.up n.le) (by omega) (entries_eq (by rw [fl.others]) all_vec) rfl
    (.some (rows_next (lv.rel.up n.le) n.fine (by omega) rows (by omega) ((fl.th (by omega)).up n.le) (fl.seals.up n.le) ⟨v2, v3, v4, v5, v6, rfl, v8⟩))

theorem step_passOffset (p n c) : X.StepOk C i (.passOffset p n c) := StepOk.heeding rfl fun k u s s' tr b₀ ev st => by
  refine and_assoc.1 ⟨tied_on st.base fun r r' h fl fine => ⟨?_, ?_⟩, fun u₁ base le mode pr => ⟨fun _ _ => False, ?_⟩⟩
  · exact heed_any (r' := r') h fine st.base.fine (entries_eq (by simp [fl.others]) all_vec) fun z => by simp [others_nil z]
  · have := cast_length fine
    exact heed_length.trans (by simp only [List.length_map, veil_others]; omega)
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, passOffset, KeyMoves.passOffset, val_bind, val_guard, val_pure] at pr ⊢
  refine done_eq ite_bind (Done.bind (rowsRun_sim base.rel base.fine) ?_)
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  simp only [heeds, veil_runs, lv.run', Option.map_some, Option.elim_some, heed_veil, veil_others, veil_sets] at pr ⊢
  refine done_eq (ite_guard _ _ and_assoc.symm) (Done.bind (Sim.guard (by simp [fl.me, fl.sets, v1, v2, v7, Frame.at])) ?_)
  rintro u₃ _ _ - n₃ -
  replace n := n.trans n₃
  refine Done.bind ((hears_sim (g := fun l => (l, .vec (poly c ((F.at p).pt l.index)))) (g' := fun l => (l, .vec (poly c ((F.at p).pt l.index)))) (s' := s') (lv.rel.up n.le) (lives_fine lv base) (by omega) (entries_plain all_vec)
    (by simpa only [n.signed, fl.others, Scene.D_at, Frame.at] using pr) nofun).cond (by simp only [n.signed, fl.others, Scene.D_at, Frame.at])) ?_
  rintro u₄ _ _ - n₄ -
  replace n := n.trans n₄
  exact .of (.pure (post_run rfl base n rfl
    (.some (rows_next (lv.rel.up n.le) n.fine (by omega) rows (by omega) ((fl.th (by omega)).up n.le) (fl.seals.up n.le) ⟨v2, v3, v4, v5, v6, v7, by rw [Scene.com_f]; rfl⟩))))

theorem step_store (p m o Q) : X.StepOk C i (.store p m o Q) := StepOk.heeding rfl fun k u s s' tr b₀ ev st => by
  refine and_assoc.1 ⟨tied_on st.base fun r r' h fl fine => ⟨?_, ?_⟩, fun u₁ base le mode pr => ⟨fun _ _ => False, ?_⟩⟩
  · exact heed_any (r' := r') h fine st.base.fine (entries_eq (by simp [fl.sets]) all_vec) fun z => by simp [z, rising]
  · have := rising_length (S := Q ∩ r'.sets.1) fun j m => by
      have := (cast_length fine).2.2.2.1 j (mem_inter.1 m).2; simp only [lines, List.mem_range'_1] at this; omega
    exact heed_length.trans (by simp only [List.length_map, veil_sets]; omega)
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, store, KeyMoves.store, State.keepRow, keepRow, val_bind, val_guard, val_pure,
    val_some?] at pr ⊢
  refine done_eq ite_bind (Done.bind (rowsRun_sim base.rel base.fine) ?_)
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  dsimp only at *
  simp only [heeds, veil_runs, lv.run', Option.map_some, Option.elim_some, heed_veil, veil_sets] at pr ⊢
  refine done_eq ite_bind (Done.bind (Sim.need (base.rel.place p).gen) ?_)
  rintro u₃ g g' - n₃ gen
  replace n := n.trans n₃
  refine done_eq (ite_guard (r'.me.new = true ∧ Q ⊆ r'.sets.1 ∧ (X.G.com old).threshold ≤ #Q) _ (by simp only [and_assoc]; rfl))
    (Done.bind (Sim.guard (by simp [fl.me, fl.sets])) ?_)
  rintro u₄ _ _ - n₄ ⟨-, -, sub, -⟩
  replace n := n.trans n₄
  rw [inter_eq_left.2 sub] at pr ⊢
  refine Done.bind ((hears_sim (g := fun i => (⟨false, i⟩, .vec o)) (g' := fun i => (⟨false, i⟩, .vec o)) (s' := s') (lv.rel.up n.le) (lives_fine lv base) (by omega)
    (entries_plain all_vec) (by simpa only [n.signed] using pr) nofun).cond (by simp only [n.signed, mem_rising])) ?_
  rintro u₅ _ _ - n₅ -
  replace n := n.trans n₅
  have key : g'.key = g.key := by rw [← gen _ le_rfl base.fine]; rfl
  have hsh : X.Stays u₁.book (·.sheet X.G ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, o, g.key⟩)
      ⟨r'.rid, X.G.com old, X.G.com new, r'.sets.2, r'.seals, r'.coin, r'.rows, o, g'.key⟩ := fun b l f => by
    simp only [Book.sheet, fl.rid (by omega) b l f, fl.seals b l f, fl.sets, v5, v6, key]
  refine Done.given (hash_gives (w' := .sheet _) fun b l f => congrArg _ (hsh b (n.le.trans l) f)) fun u₆ n₆ has => ?_
  replace n := n.trans n₆
  have name := stays_name has n.wf.fit
  have rel := (base.rel.up n.fine n.le).putRun (p := p) (n := m) .none
  have look := lookup_rel (rel.place p).rows n.fine name
  refine Done.bind (Sim.guard (rel_isNone look)) fun u₇ _ _ _ n₇ _ => .of (.pure ?_)
  replace rel := rel.up n₇.fine n₇.le
  refine Post.tags (t := []) (l := []) rfl base n₇.wf n₇.fine (n.trans n₇).le rfl ?_ rfl (by simp) nofun (by simp) nofun (n.trans n₇).signed rfl
  exact rel_row rel ⟨name.up n₇.le, by simp [v4, Frame.at], .some ⟨by simp [v4, Frame.at], hsh.up (n.trans n₇).le⟩⟩

end KeyMoves.Bytes
