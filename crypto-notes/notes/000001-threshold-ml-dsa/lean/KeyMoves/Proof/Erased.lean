import KeyMoves.Proof.Facts

/-! # Erasure, and sharings that sound places still hold -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem Earlier.sound (h : Earlier s s') {K j} (e : Sound D s' K j) : Sound D s K j :=
  let ⟨x, a, b, c, d, e, f⟩ := e; ⟨x, a, b, c, d, fun y hy => e y (h.seat _ _ hy), fun l => f (h.lost l)⟩
theorem Trace.next (hH : Injective D.H) (h : Trace D C k (s :: tr)) {x o} (c : Can (KeyMoves.step D C k x s) (o, s')) : Earlier s s' :=
  (h.step c).earlier hH (by simp)
/-- A place erases after the votes of a later committee, on claims that are true. -/
theorem Trace.erased (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) :
    (∀ p, (s.place p).gone = true → ∃ K j G K', (s.place p).seat = some (K, j) ∧ s.gens K.setting = some G ∧ (K.setting, K') ∈ s.past.triggers ∧
      After (voters G.first (s.chain K.setting)) K K') ∧
    ∀ σ K', (σ, K') ∈ s.past.triggers → ∃ G R Q, s.gens σ = some G ∧ K' ∈ voters G.first (s.chain σ) ∧ K'.Ok D ∧ K'.threshold ≤ #Q ∧
      ∀ j ∈ Q, j ∈ K'.all ∧ (j ∉ K'.bad D → ∃ q, K'.line j = some (q, q) ∧ (q, K', j, R, G.key) ∈ s.past.stored) := by
  refine h.onState ⟨nofun, nofun⟩ ?_ hs
  intro s tr x o s' h ih c
  have e := h.next hH c
  have one (p) (a : (s.place p).gone = true) : ∃ K j G K', (s'.place p).seat = some (K, j) ∧ s'.gens K.setting = some G ∧ (K.setting, K') ∈ s'.past.triggers ∧
      After (voters G.first (s'.chain K.setting)) K K' :=
    let ⟨K, j, G, K', a, b, c, d⟩ := ih.1 p a; ⟨K, j, G, K', e.seat _ _ a, e.gens _ _ b, e.triggers c, d.mono (voters_prefix _ (e.chain _))⟩
  have two (σ K') (a : (σ, K') ∈ s.past.triggers) : ∃ G R Q, s'.gens σ = some G ∧ K' ∈ voters G.first (s'.chain σ) ∧ K'.Ok D ∧ K'.threshold ≤ #Q ∧
      ∀ j ∈ Q, j ∈ K'.all ∧ (j ∉ K'.bad D → ∃ q, K'.line j = some (q, q) ∧ (q, K', j, R, G.key) ∈ s'.past.stored) :=
    let ⟨G, R, Q, a, b, c, d, f⟩ := ih.2 σ K' a
    ⟨G, R, Q, e.gens _ _ a, (voters_prefix _ (e.chain _)).subset b, c, d, fun j hj => (f j hj).imp_right fun f g => let ⟨q, u, v⟩ := f g; ⟨q, u, e.stored v⟩⟩
  rcases c.did.erases with ⟨e1, e2⟩ | ⟨p, K', R, Q, K, j, G, member, after, ok, size, claims, e1, other⟩
  · exact ⟨fun p a => one p (e2 p ▸ a), fun σ K' a => two σ K' (e1 ▸ a)⟩
  have gens : s'.gens K.setting = some G := e.gens _ _ (by
    have := (h.gen_ok List.mem_cons_self member.gen).1; rwa [← (h.seat_ok List.mem_cons_self member.seat).2.2.1] at this)
  replace after := after.mono (voters_prefix _ ((List.take_prefix _ _).trans (e.chain _)))
  refine ⟨fun q a => ?_, fun σ K₁ a => ?_⟩
  · by_cases hq : q = p
    · subst hq; exact ⟨K, j, G, K', e.seat _ _ member.seat, gens, by simp [e1], after⟩
    · exact one q (other q hq ▸ a)
  · rw [e1] at a
    rcases List.mem_cons.1 a with a | a
    · cases a
      exact ⟨G, R, Q, gens, after.1, ok, size, fun j hj => (h.claim_true hH List.mem_cons_self (claims j hj)).imp_right fun f g =>
        let ⟨q, u, v⟩ := f g; ⟨q, u, e.stored v⟩⟩
    · exact two σ K₁ a
/-- What a place has stored it holds until it loses a sharing or erases. -/
theorem Trace.stored_holds (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {K j R g} (e : (q, K, j, R, g) ∈ s.past.stored) :
    (s.place q).seat = some (K, j) ∧ ∃ G, (s.place q).gen = some G ∧ G.key = g ∧
      (q ∈ s.past.lost ∨ (s.place q).gone = true ∨ R ∈ (s.place q).rows.map (·.1)) := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  have n := h.next hH c
  by_cases old : (q, K, j, R, g) ∈ s.past.stored
  · obtain ⟨a, G, b, d, f⟩ := ih old
    refine ⟨n.seat _ _ a, G, n.gen _ _ b, d, ?_⟩
    rcases f with f | f | f
    · exact .inl (n.lost f)
    · exact .inr (.inl (n.gone _ f))
    rcases c.did.keeps with ⟨p, _, _, _, y, ⟨-, -, kp⟩, other⟩ | ⟨-, e'⟩
    · by_cases hq : q = p
      · subst hq
        rcases kp with ⟨g, -⟩ | ⟨-, -, e', -⟩
        · cases b.symm.trans g
        · simp only [e', List.map_append, List.mem_append, f, true_or, or_true]
      · simp only [other q hq, f, or_true]
    · rcases e' q with e' | ⟨-, e' | e'⟩ <;> simp only [e', f, true_or, or_true]
  rcases c.did.keeps with ⟨p, K', j', G, y, kp, -⟩ | ⟨e', -⟩
  · have seat := kp.seat h
    obtain ⟨e1, e2, kp⟩ := kp
    cases (List.mem_cons.1 (e1 ▸ e)).resolve_right old
    refine ⟨n.seat _ _ seat, G, e2, rfl, .inr (.inr ?_)⟩
    rcases kp with ⟨-, -, -, -, -, e'⟩ | ⟨-, -, e', -⟩ <;> simp [e']
  · exact (old (e' ▸ e)).elim
/-- Each sound line of the first committee has held the first sharing since genesis. -/
theorem Trace.first_held (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {G : Genesis T} {j} (e : s.gens G.first.setting = some G) (hj : j ∈ G.first.all)
    (sound : Sound D s G.first j) : ∃ p, G.first.line j = some (p, p) ∧ (s.place p).seat = some (G.first, j) ∧
      ((s.place p).gone = true ∨ (p, G.first, j, G.kid, G.key) ∈ s.past.stored ∨ ∃ v, (s.place p).firsts G.kid = some (G.key, v)) := by
  revert e sound
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e sound
  have n := h.next hH c
  rcases c.did.gensBy e with e | ⟨e1, -, held⟩
  · obtain ⟨p, line, seat, f⟩ := ih e (n.sound sound)
    refine ⟨p, line, n.seat _ _ seat, ?_⟩
    rcases f with f | f | ⟨v, f⟩
    · exact .inl (n.gone _ f)
    · exact .inr (.inl (n.stored f))
    obtain ⟨z, hz, -, -, home, -, lost⟩ := sound
    cases line.symm.trans hz
    rcases c.did.firsts_eq p with e' | ⟨g, b, _, -, -, -, e'⟩ | ⟨R, -, e'⟩ | ⟨-, e' | ⟨G', gens, gen, e'⟩⟩
    · exact .inr (.inr ⟨v, e' ▸ f⟩)
    · refine .inr (.inr ?_)
      rw [e', update_apply]; split
      · rename_i kid
        obtain ⟨_, _, -, b', -, name, -⟩ := h.first_point hH List.mem_cons_self f
        cases (Word.first.inj (hH (name.symm.trans kid))).1
        exact ⟨_, rfl⟩
      · exact ⟨v, f⟩
    · exact (lost e').elim
    · exact .inl e'
    · rw [← home] at gens; cases e.symm.trans gens
      obtain ⟨K, j', G', a, b, d, -⟩ := (h.step c).rows_stored hH (p := p) (y := (G.kid, ⟨v, none⟩)) List.mem_cons_self (by simp [(e' _ f).2])
      cases a.symm.trans (n.seat _ _ seat); cases b.symm.trans gen
      exact .inr (.inl d)
  · obtain ⟨z, hz, f⟩ := held j hj (n.sound sound)
    obtain ⟨⟨p, q⟩, hz', rfl : p = q, -, -, seat, -⟩ := sound
    cases hz.symm.trans hz'
    obtain ⟨⟨g, v⟩, f, rfl : g = G.key⟩ := Option.map_eq_some_iff.1 f
    obtain ⟨K, j', a, -⟩ := h.first_point hH List.mem_cons_self f
    rw [e1] at seat ⊢
    exact ⟨p, hz, seat _ a ▸ a, .inr (.inr ⟨v, f⟩)⟩

end KeyMoves
