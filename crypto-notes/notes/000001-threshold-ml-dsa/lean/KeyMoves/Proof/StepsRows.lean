import KeyMoves.Proof.StepsDid

/-! # The steps of resharing and repair, read backwards -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {o : List (Val T)} {p n : ℕ}

theorem did_deal (h : Can (deal D st p n) (o, st')) : Did D C k st (.deal p n) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, c⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨out, -, h⟩ := h.bind
  rw [h.last]; exact .deal a (.deal b c g)
theorem did_bind {seeds got} (h : Can (bind D st p n seeds got) (o, st')) : Did D C k st (.bind p n seeds got) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  have a : st.Live D p n r ∧ r.Rows old new := by rcases can_orElse a with a | a <;> exact ⟨a.rowsRun.1, a.rowsRun.2.2⟩
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨-, h⟩ := h.guard
  obtain ⟨clear, -, h⟩ := h.bind
  dsimp only at h
  split at h <;> rename_i e
  · rw [if_pos e] at g
    rw [h.last]; exact .bindNew a.1 (.bindNew g a.2 e (by simp)) a.2 e
  · rw [if_neg e] at g
    rw [h.last]; exact .bindOld (r := r) a.1 (.bindOld g.1 a.2 (by simpa using e) g.2) (by simpa using e)
theorem did_openCoin {hash} (h : Can (openCoin D st p n hash) (o, st')) : Did D C k st (.openCoin p n hash) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, c⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨g', h⟩ := h.guard
  rw [h.last]
  refine .openCoin a (.openCoin b c rfl (fun y hy z hz s e => g y hy z hz s (by rw [e]; rfl)) (fun e => ?_) fun e => ?_)
  · exact (if_pos e).mp g'
  · exact (if_neg (by simp [show r.me.new = false from e])).mp g'
theorem did_combine {c} (h : Can (combine D st p n c) (o, st')) : Did D C k st (.combine p n c) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .combine a (.combine b e g.1 g.2)
theorem did_commit {c row} (h : Can (commit D st p n c row) (o, st')) : Did D C k st (.commit p n c row) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨g', h⟩ := h.guard
  rw [h.last]; exact .commit (r := r) a (.commit b e g.1 g.2.1 g.2.2.1 g.2.2.2 g')
theorem did_openShare (h : Can (openShare D st p n) (o, st')) : Did D C k st (.openShare p n) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .openShare a (.openShare b e g.1 g.2) e
theorem did_echoShare {c} (h : Can (echoShare D st p n c) (o, st')) : Did D C k st (.echoShare p n c) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .echoShare a (.echoShare b e g.1 g.2.1 g.2.2)
theorem did_passOffset {c} (h : Can (passOffset D st p n c) (o, st')) : Did D C k st (.passOffset p n c) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .passOffset a (.passOffset b e g.1 g.2.1 g.2.2)
theorem did_confirm (h : Can (confirm D st p n) (o, st')) : Did D C k st (.confirm p n) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  rw [h.last]; exact .confirm a b e
theorem Can.keepRow {K j row s} (h : Can (st.keepRow D p K j row s) (o, st')) :
    (st.place p).rows.lookup (D.H (.sheet s)) = none ∧ st' = st.withRow D p (st.place p) K j row s := by
  obtain ⟨g, h⟩ := h.guard
  exact ⟨by simpa using g, h.last⟩
theorem did_store {offset Q} (h : Can (store D st p n offset Q) (o, st')) : Did D C k st (.store p n offset Q) st' := by
  obtain ⟨⟨r, old, new⟩, a, h⟩ := h.bind
  obtain ⟨a, b, e⟩ := a.rowsRun
  obtain ⟨G, c, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨f, rfl⟩ := h.keepRow
  have := Did.store (C := C) (k := k) a b e c g.1 g.2.1 g.2.2.1 g.2.2.2 rfl (by simpa using f)
  convert this using 1; simp [State.withRow, State.putRun, State.put_put]

theorem did_ask {K j names} (h : Can (ask D st p K j names) (o, st')) : Did D C k st (.ask p K j names) st' := by
  obtain ⟨⟨own, u, G⟩, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .ask a.member g.1 g.2 rfl
theorem forall₂_right {X Y : Type} {R : X → Y → Prop} {l r} (h : List.Forall₂ R l r) {y} (hy : y ∈ r) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons a _ ih => rcases List.mem_cons.1 hy with rfl | hy
                   · exact ⟨_, by simp, a⟩
                   · obtain ⟨x, hx, e⟩ := ih hy; exact ⟨x, by simp [hx], e⟩
theorem did_answer {q} (h : Can (answer D st p q) (o, st')) : Did D C k st (.answer p q) st' := by
  obtain ⟨⟨K, j, G⟩, a, h⟩ := h.bind
  obtain ⟨rfl, h⟩ := h.guard
  obtain ⟨cells, c, h⟩ := h.bind
  rw [h.last]
  refine .answer (a := ⟨_, _, cells⟩) a.member rfl rfl rfl fun y hy => ?_
  obtain ⟨⟨name, row, s⟩, hz, e⟩ := forall₂_right (can_mapM c) hy
  obtain ⟨pad, -, e⟩ := e.bind
  cases e.done
  obtain ⟨⟨name', v, w⟩, hw, e⟩ := List.mem_filterMap.1 hz
  split at hw
  · obtain ⟨⟨row', s'⟩, rfl, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨‹_›, by simpa using (List.mem_filter.1 hw).2, v, row, s, (List.mem_filter.1 hw).1, rfl⟩
  · cases hw
theorem did_file {a} (h : Can (file D st p n a) (o, st')) : Did D C k st (.file p n a) st' := by
  obtain ⟨⟨K, u, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨q, j⟩, b, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  dsimp only at h
  split at h <;> rename_i e
  · obtain ⟨cells, c, h⟩ := h.bind
    rw [h.last]
    refine .file m.member b g.1 g.2.1 g.2.2.1 g.2.2.2 fun y hy => ?_
    obtain ⟨z, hz, e'⟩ := forall₂_right (can_mapM c) hy
    obtain ⟨pad, -, e'⟩ := e'.bind
    cases e'.done
    split at hz
    · exact ⟨‹_›, _, e, z, (List.mem_filter.1 hz).1, by simpa using (List.mem_filter.1 hz).2, rfl, rfl⟩
    · cases hz
  · obtain ⟨cells, c, h⟩ := h.bind
    cases c.done
    rw [h.last]
    exact .file (cells := []) m.member b g.1 g.2.1 g.2.2.1 g.2.2.2 (by simp)
theorem did_testCell {s X j} (h : Can (testCell D st p s X j) (o, st')) : Did D C k st (.testCell p s X j) st' := by
  obtain ⟨⟨K, u, G⟩, m, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨⟨c, a, b, e⟩, h⟩ := h.guard
  rw [h.last]; exact .testCell m.member g.1 g.2.1 g.2.2 a b e
theorem did_mend {s X Q} (h : Can (mend D st p s X Q) (o, st')) : Did D C k st (.mend p s X Q) st' := by
  obtain ⟨⟨K, u, G⟩, m, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨g', h⟩ := h.guard
  obtain ⟨f, rfl⟩ := h.keepRow
  exact .mend m.member g.1 g.2.1 g.2.2 g'.1 g'.2 f

end KeyMoves
