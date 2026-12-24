import KeyMoves.Proof.StepsDid

/-! # The steps of the first key, genesis, loads and erasure, read backwards -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {o : List (Val T)} {p n : ℕ}

theorem did_enter {K j} (h : Can (enter D st p K j) (o, st')) : Did D C k st (.enter p K j) st' := by
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .enter g.1 (by simpa using g.2.1) g.2.2.1 g.2.2.2.1 g.2.2.2.2
theorem did_bear {g b key} (h : Can (bear D st g b) (o, st')) : Did D C k st (.bear g b key) st' := by
  obtain ⟨e, h⟩ := h.guard
  rw [h.last]; exact .bear (by simpa using e.1) e.2.1 e.2.2
theorem did_keepFirst {g} (h : Can (keepFirst D C k st p g) (o, st')) : Did D C k st (.keepFirst p g) st' := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind
  obtain ⟨b, c, h⟩ := h.some
  obtain ⟨e, h⟩ := h.guard
  have a : st.Sits D p K j := a.seat
  rw [h.last]; clear h
  obtain ⟨e1, rfl, e⟩ := e
  exact .keepFirst a c (by simpa using e1) e.1 e.2
theorem did_badPoint {g j} (h : Can (badPoint D C k st p g j) (o, st')) : Did D C k st (.badPoint p g j) st' := by
  obtain ⟨b, c, h⟩ := h.some
  obtain ⟨e, h⟩ := h.guard
  rw [h.last]; exact .badPoint c e.1 e.2
theorem did_publish {σ G} (h : Can (publish D st σ G) (o, st')) : Did D C k st (.publish σ G) st' := by
  obtain ⟨e, h⟩ := h.guard
  rw [h.last]; exact .publish (by simpa using e.1) e.2
theorem did_takeGenesis (h : Can (takeGenesis D st p) (o, st')) : Did D C k st (.takeGenesis p) st' := by
  obtain ⟨G, a, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  dsimp only at h
  split at h <;> rename_i e
  · obtain ⟨⟨K, j⟩, b, h⟩ := h.some
    obtain ⟨⟨g', v⟩, c, h⟩ := h.some
    obtain ⟨e', h⟩ := h.guard
    rw [h.last]; clear h
    obtain ⟨rfl, rfl⟩ : K = G.first ∧ g' = G.key := e'
    exact .genesisFirst a g.1 (by simpa using g.2.1) g.2.2 b c
  · rw [h.last]
    simp only [not_or] at e
    exact .genesisLater a g.1 (by simpa using g.2.1) g.2.2 e.1 e.2.1 (by simpa using e.2.2)

theorem same_line {K j G su s j'} (m : st.Member D p K j G) (a : st.Admits D p su s j') : st.Admits D p su s j := by
  obtain ⟨K', b⟩ := a.sits; rw [(m.toSits.unique b).2]; exact a
theorem did_bare {R su} (h : Can (bare D st p R su) (o, st')) : Did D C k st (.bare p R su) st' := by
  obtain ⟨v, a, h⟩ := h.bind
  obtain ⟨s, j, row, a, b, c⟩ := a.barePoint
  rw [h.last]; exact .bare a b c
theorem did_vouch {R su c} (h : Can (vouch D st p R su c) (o, st')) : Did D C k st (.vouch p R su c) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨v, a, h⟩ := h.bind
  obtain ⟨s, j', row, a, b, e⟩ := a.barePoint
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .vouch m.member (same_line m.member a) b e g.1
theorem did_holdBare {R su shift rest Q} (h : Can (holdBare D st p R su shift rest Q) (o, st')) : Did D C k st (.holdBare p R su shift rest Q) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨s, j', y⟩, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨g', h⟩ := h.guard
  rw [h.last]; exact .holdBare m.member (same_line m.member a.admitted.1) g.1 g.2 rfl g'
theorem did_drawSalt {R su} (h : Can (drawSalt D st p R su) (o, st')) : Did D C k st (.drawSalt p R su) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨s, j', y⟩, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .drawSalt m.member (same_line m.member a.admitted.1) g.1 g.2
theorem did_sendTerm {r} (h : Can (sendTerm D st p r) (o, st')) : Did D C k st (.sendTerm p r) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨s, j', y⟩, a, h⟩ := h.bind
  obtain ⟨⟨nc, source, su⟩, b, h⟩ := h.some
  obtain ⟨row, c, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨v, -, h⟩ := h.bind
  obtain ⟨w, -, h⟩ := h.bind
  rw [h.last]
  exact .sendTerm m.member (same_line m.member a.admitted.1) (by rw [g.2.2.1]; exact b) c g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.1
    (a.admitted.2 ▸ g.2.2.2.2.2.1) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2
theorem did_sendVerdict {name e} (h : Can (sendVerdict D st p name e) (o, st')) : Did D C k st (.sendVerdict p name e) st' := by
  obtain ⟨l, b, h⟩ := h.some
  obtain ⟨⟨s, j, y⟩, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨_, -, h⟩ := h.bind
  obtain ⟨_, -, h⟩ := h.bind
  obtain ⟨_, -, h⟩ := h.bind
  rw [h.last]; exact .sendVerdict b a.admitted.1 (by simpa using g)
theorem did_testVerdict {name sum} (h : Can (testVerdict D st p name sum) (o, st')) : Did D C k st (.testVerdict p name sum) st' := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind
  obtain ⟨l, b, h⟩ := h.some
  obtain ⟨⟨g, own⟩, c, h⟩ := h.some
  rw [h.last]
  split
  · exact .testPass a.seat b c ‹_›
  · exact .testFail a.seat b c ‹_›
theorem did_holdPadded {r e Q} (h : Can (holdPadded D st p r e Q) (o, st')) : Did D C k st (.holdPadded p r e Q) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨s, j', y⟩, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  obtain ⟨g', h⟩ := h.guard
  rw [h.last]; exact .holdPadded m.member (same_line m.member a.admitted.1) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2 rfl g'
theorem did_grow {σ b} (h : Can (grow st σ b) (o, st')) : Did D C k st (.grow σ b) st' := by
  rw [h.last]; exact .grow
theorem did_see (h : Can (see D st p n) (o, st')) : Did D C k st (.see p n) st' := by
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .see g.1 g.2
theorem did_erase {K' R Q} (h : Can (erase D st p K' R Q) (o, st')) : Did D C k st (.erase p K' R Q) st' := by
  obtain ⟨⟨K, j, G⟩, m, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .erase m.member g.1 g.2.1 g.2.2.1 g.2.2.2

end KeyMoves
