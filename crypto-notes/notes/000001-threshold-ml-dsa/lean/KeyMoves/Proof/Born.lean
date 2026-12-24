import KeyMoves.Proof.FactsRows

/-! # Keys in use were born -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem isSome_keeps (h : Before s s') {g} (e : (s.births g).isSome) : (s'.births g).isSome := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 e; rw [h.births _ _ e]; rfl
theorem Trace.stored_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) : ∀ p K j R g, (p, K, j, R, g) ∈ s.past.stored → (s.births g).isSome := by
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c p K j R g e
  refine isSome_keeps c.did.before ?_
  rcases c.did.keeps with ⟨q, K', j', G, y, kp, -⟩ | ⟨e', -⟩
  swap; · exact ih p K j R g (e' ▸ e)
  have seat := kp.seat h
  obtain ⟨e1, -, e2⟩ := kp
  rw [e1] at e
  rcases List.mem_cons.1 e with e | e
  swap; · exact ih p K j R g e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rcases e2 with ⟨-, -, first, -⟩ | ⟨gen, -, -, row, sh, rfl, key, ⟨n, r, Q, live, step, rows, -, -, size, heard, sheet⟩ | ⟨-, X, many, claims⟩⟩
  · obtain ⟨_, _, -, b, e, -⟩ := h.first_point hH List.mem_cons_self first
    rw [Option.mem_def.1 e]; rfl
  · obtain ⟨-, q, m, r', P, w, rows', ten, -, task, -⟩ := h.store_from hH gen live step rows size heard sheet
    obtain ⟨G', a, b⟩ := h.run_key w task
    obtain ⟨_, _, _, _, e⟩ := id rows'
    obtain ⟨s₀, h₀, z, hz, -⟩ := h.run_point w e (h.passed hH w rows' (by omega)).1
    obtain ⟨K₀, j₀, G₀, -, u, v, -⟩ := h.rows_stored hH h₀ (mem_of_lookup hz)
    cases a.symm.trans ((h.before h₀).gen _ _ u)
    exact key ▸ b ▸ ih _ _ _ _ _ ((h.before h₀).stored v)
  · obtain ⟨l, hl, good⟩ := Com.exists_good (h.seat_ok List.mem_cons_self seat).2.2.2 many
    obtain ⟨q, -, e⟩ := (h.claim_true hH List.mem_cons_self (claims l hl)).2 good
    exact ih _ _ _ _ _ e
theorem Trace.row_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {G y} (hG : (s.place p).gen = some G) (e : y ∈ (s.place p).rows) :
    (s.births G.key).isSome := by
  obtain ⟨K, j, G', -, a, b, -⟩ := h.rows_stored hH hs e
  cases hG.symm.trans a; exact h.stored_born hH hs _ _ _ _ _ b
theorem Trace.load_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {name} : ∀ l, (s.place p).loads name = some l → name = D.H (.order l.order) ∧
    (∀ y ∈ l.last, ∃ e, y.1 = D.H (.chain name e)) ∧ ∃ G, l.order.gen = D.H (.genesis G) ∧ (s.births G.key).isSome := by
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c l e
  have d := c.did
  rcases d.loads e with e | ⟨rfl, a, b⟩ | ⟨v, l₀, own, -, e₀, -, rfl⟩
  · obtain ⟨a, b, G, u, v⟩ := ih l e; exact ⟨a, b, G, u, isSome_keeps d.before v⟩
  · refine ⟨a, by simp [b], ?_⟩
    suffices ∃ G, l.order.gen = D.H (.genesis G) ∧ (s.births G.key).isSome from let ⟨G, u, v⟩ := this; ⟨G, u, isSome_keeps d.before v⟩
    generalize l.order = o at d
    cases d with | sendTerm member _ _ source gen => exact ⟨_, gen, h.row_born hH List.mem_cons_self member.gen (mem_of_lookup source)⟩
  · obtain ⟨a, -, G, u, v⟩ := ih l₀ e₀
    exact ⟨a, by rintro _ ⟨⟩; exact ⟨_, rfl⟩, G, u, isSome_keeps d.before v⟩
/-- A name of a working key that an honest place has signed stands on a key that was born. -/
theorem Trace.signed_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {K l kid G} (e : (q, D.H (.claim K l .loaded kid)) ∈ s.logs.sigs)
    (name : (∃ K R su v rest, kid = D.H (.bare (D.H (.genesis G)) K R su v rest)) ∨
      ∃ (o : Order T) (v : T.V), kid = D.H (.padded (D.H (.chain (D.H (.order o)) v))) ∧ o.gen = D.H (.genesis G)) : (s.births G.key).isSome := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  refine isSome_keeps c.did.before ?_
  obtain ⟨w, e, sg⟩ | e := (c.did.sigs e).symm
  swap; · exact ih e
  replace e := hH e
  dsimp only at sg
  cases sg <;> cases e
  case inl.vouch.refl =>
    have member := ‹State.Member ..›; have source := ‹List.lookup _ _ = _›
    obtain ⟨_, _, _, _, _, e⟩ | ⟨_, _, e, -⟩ := name
    · cases hH (Word.bare.inj (hH e)).1
      exact h.row_born hH List.mem_cons_self member.gen (mem_of_lookup source)
    · cases hH e
  case inl.pass.refl =>
    have load := ‹Local.loads _ _ = _›; have last := ‹Load.last _ = _›
    obtain ⟨a, b, G', u, v⟩ := h.load_born hH List.mem_cons_self _ load
    obtain ⟨z, b⟩ := b _ last
    obtain ⟨_, _, _, _, _, e⟩ | ⟨o, _, e, gen⟩ := name
    · cases hH e
    · have := Word.order.inj (hH (a.symm.trans (Word.chain.inj (hH (b.symm.trans (Word.padded.inj (hH e))))).1))
      cases hH (u.symm.trans (this ▸ gen)); exact v
/-- A place that stores a sharing or holds a working key has a key that was born. -/
theorem Trace.key_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {G} (hG : (s.place p).gen = some G)
    (e : (∃ y, y ∈ (s.place p).rows) ∨ ∃ kid w, (s.place p).works kid = some w) : (s.births G.key).isSome := by
  rcases e with ⟨y, e⟩ | ⟨kid, w, e⟩
  · exact h.row_born hH hs hG e
  suffices ∃ G, (s.place p).gen = some G ∧ (s.births G.key).isSome by obtain ⟨G', a, b⟩ := this; cases hG.symm.trans a; exact b
  clear hG; revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  suffices ∃ G, (s.place p).gen = some G ∧ (s.births G.key).isSome from let ⟨G, a, b⟩ := this; ⟨G, c.did.genKeeps a, isSome_keeps c.did.before b⟩
  rcases c.did.works e with e | ⟨K, j, G, y, Q, member, -, signed, e⟩
  · exact ih e
  obtain ⟨l, hl, good⟩ := Com.exists_good (h.seat_ok List.mem_cons_self member.seat).2.2.2 (Q := Q) (by
    rcases e with ⟨_, _, -, -, -, -, e⟩ | ⟨_, -, -, -, -, -, -, -, -, e⟩ <;> omega)
  obtain ⟨q, -, -, sg⟩ := h.claim_good hH good (signed l hl)
  exact ⟨G, member.gen, h.signed_born hH List.mem_cons_self sg (e.imp (fun ⟨_, _, _, e, _⟩ => ⟨_, _, _, _, _, e⟩) fun ⟨o, _, e, _, _, g, _⟩ => ⟨o, _, e, g⟩)⟩

end KeyMoves
