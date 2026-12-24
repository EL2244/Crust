import KeyMoves.Proof.FactsHeld

/-! # Repairs and signatures -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem Trace.asked_seat (h : Trace D C k tr) (hs : s ∈ tr) {y j} (e : (s.place p).asked n = some (y, j)) : ∃ K u, (s.place p).seat = some (K, u) ∧
    y.K.Ok D ∧ y.asker = (if y.K = K then u else 0) ∧ (∃ x ∈ y.K.line j, y.ct.target = x.1) ∧ ∃ c, y.ct.secret = .kept p y.K j c := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  rcases c.did.askedBy e with e | ⟨K, u, G, member, ok, line, asker, ct⟩
  · obtain ⟨K, u, a, rest⟩ := ih e; exact ⟨K, u, c.did.seatKeeps a, rest⟩
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 line
    exact ⟨K, u, c.did.seatKeeps member.seat, ok, asker, ⟨z, hz, by rw [ct, Local.toward, hz]; rfl⟩, _, by rw [ct]; rfl⟩
theorem Trace.asked_ok (h : Trace D C k tr) (hs : s ∈ tr) {y j K u} (e : (s.place p).asked n = some (y, j)) (hK : (s.place p).seat = some (K, u)) :
    y.K.Ok D ∧ y.asker = (if y.K = K then u else 0) ∧ (∃ x ∈ y.K.line j, y.ct.target = x.1) ∧ ∃ c, y.ct.secret = .kept p y.K j c := by
  obtain ⟨K', u', a, rest⟩ := h.asked_seat hs e
  cases hK.symm.trans a; exact rest
theorem Trace.answer_logged (hH : Injective D.H) (h : Trace D C k (st :: tr)) {y j w} (e : (st.place p).asked n = some (y, j)) (hj : j ∉ y.K.bad D)
    (ht : st.Tagged D y.ct.secret w) : (y.ct.secret, D.H w) ∈ st.logs.tags := by
  obtain ⟨K, u, a, -, -, ⟨x, hx, -⟩, c, hc⟩ := h.asked_seat List.mem_cons_self e
  exact ht.resolve_left (hc ▸ h.kept_hidden hH (h.seat_ok List.mem_cons_self a).1 (mem_sdiff.2 ⟨Com.mem_all_of_line hx, hj⟩))
theorem Key.stray_ne (a b : ℕ) (x : Key T) : x ≠ .stray a b x := fun e => by
  have := congrArg sizeOf e; simp at this
/-- The step that gave the tag on an answer is the answer of the place of the line that was asked. -/
theorem Trace.answer_step (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {x y j a o} (d : Did D C k s x s') (ok : y.K.Ok D)
    (hl : ∃ z ∈ y.K.line j, y.ct.target = z.1) (h0 : (y.ct.secret, D.H (.answer y o a)) ∉ s.logs.tags)
    (h1 : (y.ct.secret, D.H (.answer y o a)) ∈ s'.logs.tags) : ∃ q G, x = .answer q y ∧ y.K.line j = some (q, q) ∧ s.Member D q y.K j G ∧
      a.claims = (s.place q).rows.map (fun z => (y.K, z.1, G.key)) ∧ s'.logs.tags = s.logs.tags ++ [(y.ct.secret, D.H (.answer y o a))] := by
  obtain ⟨q, j', G, rfl, member, key, claims, tags⟩ := (d.answers hH h1).resolve_left h0
  obtain ⟨z, hz, e⟩ := hl
  have target : y.ct.target = q := by_contra fun n => Key.stray_ne _ _ _ (by rwa [Ct.open, if_neg n] at key)
  have line := (h.seat_ok hs member.seat).2.1
  cases ok.line_inj hz line (e.symm.trans target)
  exact ⟨q, G, rfl, line, member, claims, tags⟩
/-- A valid tag on an answer from a line outside `C` shows the answer that the place of this line gave. -/
theorem Trace.answer_good (hH : Injective D.H) {t} (h : TraceOn D C k t (st :: tr)) {y j a o} (e : (st.place p).asked n = some (y, j)) (hj : j ∉ y.K.bad D)
    (ht : st.Tagged D y.ct.secret (.answer y o a)) : ∃ q out s₀ s₁ pre post, st :: tr = post ++ s₁ :: s₀ :: pre ∧ y.K.line j = some (q, q) ∧
      (s₀.place q).seat = some (y.K, j) ∧ val t (answer D s₀ q y) = some (out, s₁) ∧ s₁.logs.tags = s₀.logs.tags ++ [(y.ct.secret, D.H (.answer y o a))] := by
  obtain ⟨K, u, -, ok, -, hl, -⟩ := h.trace.asked_seat List.mem_cons_self e
  obtain ⟨x, out, s₀, s₁, pre, post, split, -, h0, h1, v⟩ := h.began (P := fun s => (y.ct.secret, D.H (.answer y o a)) ∈ s.logs.tags) nofun
    List.mem_cons_self (h.trace.answer_logged hH e hj ht)
  obtain ⟨q, G, rfl, line, member, -, tags⟩ := h.trace.answer_step hH (s := s₀) (by simp [split]) (Can.of_val v).did ok hl h0 h1
  exact ⟨q, out, s₀, s₁, pre, post, split, line, member.seat, v, tags⟩
/-- A claim is filed under a line of a committee, and under a line outside `C` it is true. -/
theorem Trace.claim_true (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {K j R g} (e : (K, j, R, g) ∈ (s.place p).claims) :
    j ∈ K.all ∧ (j ∉ K.bad D → ∃ q, K.line j = some (q, q) ∧ (q, K, j, R, g) ∈ s.past.stored) := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  rcases c.did.claimsBy e with e | ⟨n, y, a, K', u, G, -, asked, tagged, rfl, e⟩
  · exact (ih e).imp_right fun ih hj => let ⟨q, a, b⟩ := ih hj; ⟨q, a, c.did.storedKeeps b⟩
  obtain ⟨-, -, -, ok, -, hl, -⟩ := h.asked_seat List.mem_cons_self asked
  refine ⟨let ⟨_, hz, _⟩ := hl; Com.mem_all_of_line hz, fun hj => ?_⟩
  obtain ⟨x, out, s₀, s₁, pre, post, split, -, h0, h1, v⟩ := h.began (P := fun s => (y.ct.secret, D.H (.answer y _ a)) ∈ s.logs.tags) nofun
    List.mem_cons_self (h.answer_logged hH asked hj tagged)
  have h₀ : s₀ ∈ s :: tr := by simp [split]
  obtain ⟨q, G, rfl, line, member, claims, -⟩ := h.answer_step hH h₀ v.did ok hl h0 h1
  rw [claims] at e
  obtain ⟨z, hz, e⟩ := List.mem_map.1 e
  obtain ⟨K', j', G', a, b, stored, -⟩ := h.rows_stored hH h₀ hz
  cases member.seat.symm.trans a; cases member.gen.symm.trans b; cases e
  exact ⟨q, line, c.did.storedKeeps ((h.earlier hH h₀).stored stored)⟩
/-- Honest keys under a stream are parts of set-ups or salts in answers. -/
theorem Trace.wrap_origin (h : Trace D C k (st :: tr)) {w} (e : w ∈ st.logs.wraps) :
    (∃ p n r l, Was (st :: tr) p n r ∧ l ∈ r.cast ∧ r.Sent D p 2 l (.part w)) ∨
    ∃ p K j y name c rid x, (st.place p).seat = some (K, j) ∧ y.K = K ∧ y.asker ≠ j ∧ K.line y.asker = some x ∧
      w = ⟨.prf (.kept p K y.asker c) (D.H (.saltPad y p name ⟨x.1, .kept p K y.asker c⟩)), [saltOf D p rid K y.asker]⟩ := by
  revert e
  refine h.onHead nofun (fun s tr ih e => (ih e).imp_left fun ⟨p, n, r, l, a, b⟩ => ⟨p, n, r, l, a.tail, b⟩) ?_
  intro s tr x o s' h ih c e
  rcases c.did.wrapsBy e with e | ⟨p, n, r, K, kind, I, j, run, step, invite, hj, rfl⟩ | ⟨p, j, G, y, name, a, rid, z, member, h1, h2, rfl⟩
  · exact (ih e).imp (fun ⟨p, n, r, l, a, b⟩ => ⟨p, n, r, l, a.tail, b⟩) fun ⟨p, K, j, y, name, a, rid, z, seat, b⟩ =>
      ⟨p, K, j, y, name, a, rid, z, c.did.seatKeeps seat, b⟩
  · exact .inl ⟨p, n, r, ⟨false, j⟩, .head run, mem_roles.2 hj, .inl ⟨rfl, step, K, kind, I, invite, rfl, rfl⟩⟩
  · exact .inr ⟨p, _, j, y, name, a, rid, z, c.did.seatKeeps member.seat, rfl, h1, h2, rfl⟩
/-- A valid signature of a line outside `C` is in the log of its place, which sits at this line. -/
theorem Trace.claim_good (hH : Injective D.H) (h : Trace D C k (st :: tr)) {K : Com T} {l tag body} (hl : l ∉ K.bad D)
    (e : st.Signed D K l (.claim K l tag body)) : ∃ q, K.line l = some (q, q) ∧ (st.place q).seat = some (K, l) ∧ (q, D.H (.claim K l tag body)) ∈ st.logs.sigs := by
  obtain ⟨⟨a, q⟩, line, e⟩ := e
  obtain ⟨rfl : a = q, named⟩ := Com.good_line line hl
  replace e := e.resolve_left (by simpa using named)
  refine ⟨a, line, ?_, e⟩
  revert e
  refine h.onState nofun ?_ List.mem_cons_self
  intro s tr x o s' h ih c e
  refine c.did.seatKeeps ?_
  rcases c.did.signs hH e with e | e | ⟨n, r, kind, I, run, invite, rfl⟩
  · exact ih e
  · exact e
  · rw [h.seatOfRun List.mem_cons_self run, invite]; rfl

end KeyMoves
