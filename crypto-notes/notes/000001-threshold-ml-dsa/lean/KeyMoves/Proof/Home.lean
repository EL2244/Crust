import KeyMoves.Proof.Kept

/-! # A key stays in its setting if each resharing does -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)}

/-- Both committees of the invitation name one setting. -/
abbrev Invite.OneSetting (v : Invite T) : Prop := (v.side false).setting = (v.side true).setting
/-- Each run of the course has such an invitation. -/
def RunsAtHome (tr : List (State T)) : Prop := ∀ p n r, Was tr p n r → r.invite.OneSetting
theorem RunsAtHome.start : RunsAtHome [({} : State T)] := by
  rintro p n r ⟨s, hs, e⟩; cases List.mem_singleton.1 hs; cases e
theorem RunsAtHome.step {x} (h : RunsAtHome (s :: tr)) (d : Did D C k s x s') (one : ∀ p v new, x = .invite p v new → v.OneSetting) :
    RunsAtHome (s' :: s :: tr) := by
  rintro p n r ⟨z, hz, e⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · rcases d.run_step e with e | ⟨e, -⟩ | ⟨r₀, live, next⟩
    · exact h p n r (.head e)
    · exact one _ _ _ e
    · rw [next.alike.1]; exact h p n r₀ (.head live.run)
  · exact h p n r ⟨z, hz, e⟩

/-- A sharing of a key is stored only in the setting of the committee at which the key was born. -/
theorem Trace.stored_home (hH : Injective D.H) (h : Trace D C k tr) (one : RunsAtHome tr) (hs : s ∈ tr) :
    ∀ p K j R g, (p, K, j, R, g) ∈ s.past.stored → ∃ b ∈ s.births g, b.K.setting = K.setting := by
  refine h.all (P := fun s => ∀ p K j R g, (p, K, j, R, g) ∈ s.past.stored → ∃ b ∈ s.births g, b.K.setting = K.setting) nofun ?_ hs
  intro s pre x s' sub h d ih p K j R g e
  suffices ∃ b ∈ s.births g, b.K.setting = K.setting from this.imp fun b hb => ⟨d.birthKeeps hb.1, hb.2⟩
  rcases d.keeps with ⟨q, K', j', G, y, kp, -⟩ | ⟨e', -⟩
  swap; · exact ih p K j R g (e' ▸ e)
  have seat := kp.seat h
  obtain ⟨e1, -, e2⟩ := kp
  rw [e1] at e
  rcases List.mem_cons.1 e with e | e
  swap; · exact ih p K j R g e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rcases e2 with ⟨-, -, first, -⟩ | ⟨gen, -, -, row, sh, rfl, key, ⟨n, r, Q, live, step, rows, -, -, size, heard, sheet⟩ | ⟨-, X, many, claims⟩⟩
  · obtain ⟨_, _, seat', b, e, -, home, -⟩ := h.first_point hH List.mem_cons_self first
    cases seat.symm.trans seat'
    exact ⟨b, e, by rw [home]⟩
  · obtain ⟨-, q, m, r', P, w, rows', ten, -, task, -⟩ := h.store_from hH gen live step rows size heard sheet
    obtain ⟨G', a, b⟩ := h.run_key w task
    obtain ⟨_, _, _, _, e⟩ := id rows'
    have old := (h.passed hH w rows' (by omega)).1
    obtain ⟨s₀, h₀, z, hz, -⟩ := h.run_point w e old
    obtain ⟨K₀, j₀, G₀, seat₀, u, v, -⟩ := h.rows_stored hH h₀ (mem_of_lookup hz)
    cases a.symm.trans ((h.before h₀).gen _ _ u)
    have side := (h.seat_of_run w).symm.trans ((h.before h₀).seat _ _ seat₀)
    have same := one q m r' (w.within ((List.suffix_cons ..).trans sub).subset)
    rw [old] at side
    cases side
    obtain ⟨c, hc, home⟩ := ih _ _ _ _ _ ((h.before h₀).stored v)
    exact ⟨c, key ▸ b ▸ hc, home.trans (same.trans (by rw [e]; rfl))⟩
  · obtain ⟨l, hl, good⟩ := Com.exists_good (h.seat_ok List.mem_cons_self seat).2.2.2 many
    obtain ⟨q, -, e⟩ := (h.claim_true hH List.mem_cons_self (claims l hl)).2 good
    exact ih _ _ _ _ _ e
/-- If a line of the first committee is sound, the key of genesis was born at this committee. -/
theorem Trace.first_born (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {σ} {G : Genesis T} {j} (e : s.gens σ = some G) (hj : j ∈ G.first.all)
    (sound : Sound D s G.first j) : ∃ b ∈ s.births G.key, b.K = G.first := by
  revert e sound
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e sound
  replace sound := (h.next hH c).sound sound
  suffices ∃ b ∈ s.births G.key, b.K = G.first from this.imp fun b hb => ⟨c.did.birthKeeps hb.1, hb.2⟩
  rcases c.did.gensBy e with e | ⟨-, -, held⟩
  · exact ih e sound
  · obtain ⟨z, hz, f⟩ := held j hj sound
    obtain ⟨z', hz', -, -, -, seat, -⟩ := sound
    cases hz.symm.trans hz'
    obtain ⟨⟨g, v⟩, f, rfl : g = G.key⟩ := Option.map_eq_some_iff.1 f
    obtain ⟨K, j', a, b, hb, -, home, -⟩ := h.first_point hH List.mem_cons_self f
    cases seat _ a
    exact ⟨b, hb, home⟩
/-- Each committee that caused an erasure names the setting of the first one. -/
theorem Trace.trigger_home (hH : Injective D.H) (h : Trace D C k (st :: tr)) (one : RunsAtHome (st :: tr)) {σ G} (gens : st.gens σ = some G)
    (ok : G.first.Ok D) (few : ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f)
    {K} (a : (σ, K) ∈ st.past.triggers) : K.setting = G.first.setting := by
  have hs : st ∈ st :: tr := List.mem_cons_self
  obtain ⟨G', R, Q, b, -, ok', size, claims⟩ := (h.erased hH hs).2 _ _ a
  cases gens.symm.trans b
  obtain ⟨j, hj⟩ := card_pos.1 ((Nat.succ_pos _).trans_le (enough_sound (fun j hj => (claims j hj).1) (ok'.le_threshold.trans size) (few _ (.inr a))))
  obtain ⟨hj, sound⟩ := mem_filter.1 hj
  obtain ⟨q, -, e⟩ := (claims j hj).2 (by
    obtain ⟨z, hz, e, named, -⟩ := sound
    simp [Com.bad, Option.mem_def.1 hz, e, ← e ▸ named])
  obtain ⟨b, hb, home⟩ := h.stored_home hH one hs _ _ _ _ _ e
  obtain ⟨i, hi⟩ := card_pos.1 ((Nat.succ_pos _).trans_le (enough_sound (Subset.refl G.first.all)
    (by rw [Com.card_all]; have := ok.2.2.1; omega) (few _ (.inl rfl))))
  obtain ⟨b', hb', born⟩ := h.first_born hH hs gens (mem_filter.1 hi).1 (mem_filter.1 hi).2
  cases hb.symm.trans hb'
  rw [← home, born]

end KeyMoves
