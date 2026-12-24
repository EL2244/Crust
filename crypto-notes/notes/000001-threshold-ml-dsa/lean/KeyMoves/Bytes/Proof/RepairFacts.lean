import KeyMoves.Proof.Facts
import KeyMoves.Proof.KeyOrigins

/-! # Salts and answers of repairs in the table game -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p n : ℕ}

theorem Passed.within {tr' : List (State T)} {rid} (a : Passed tr rid) (h : tr ⊆ tr') : Passed tr' rid :=
  let ⟨p, n, r, old, new, w, b⟩ := a; ⟨p, n, r, old, new, w.within h, b⟩
theorem Trace.row_passed (hH : Injective D.H) (h : Trace D C k (st :: tr)) {name v row sh} (e : (name, ⟨v, some (row, sh)⟩) ∈ (st.place p).rows) :
    name = D.H (.sheet sh) ∧ Passed (st :: tr) sh.rid := by
  obtain ⟨K, j, G, a, b, -⟩ := h.rows_stored hH List.mem_cons_self e
  obtain ⟨c, -, -, -, q, m, r, _, w, rows, step, rid, -⟩ := h.stored_row hH List.mem_cons_self e a b
  exact ⟨c, q, m, r, _, _, w, rows, rid, by omega⟩
/-- The salt of a stored row under the stream of an answer. -/
def SaltWrap (D : Design T) (tr : List (State T)) (w : Wrap T) : Prop := ∃ p c y x sh, D.named p = false ∧ y.K.line y.asker = some x ∧ Passed tr sh.rid ∧
  w = ⟨.prf (.kept p y.K y.asker c) (D.H (.saltPad y p (D.H (.sheet sh)) ⟨x.1, .kept p y.K y.asker c⟩)), [saltOf D p sh.rid y.K y.asker]⟩
theorem Trace.wrap_from (hH : Injective D.H) (h : Trace D C k (st :: tr)) {w} (e : w ∈ st.logs.wraps) :
    ((∃ a rid g x, w.stream = .prf a (D.H (.send rid g x))) ∧ ∀ key ∈ w.keys, key = .own 0 ∨ ∃ a rid W, key = .prf a (D.H (.down rid W)) ∨ key = .prf a (D.H (.top rid W))) ∨
    SaltWrap D (st :: tr) w := by
  have up {s : State T} {tr} (a : SaltWrap D tr w) : SaltWrap D (s :: tr) w :=
    let ⟨p, c, y, x, sh, a, b, d, e⟩ := a; ⟨p, c, y, x, sh, a, b, d.within (List.subset_cons_self _ _), e⟩
  revert e
  refine h.onHead nofun (fun s tr ih e => (ih e).imp_right up) ?_
  intro s tr x o s' h ih c e
  have d := c.did
  cases d <;> first | exact (ih e).imp_right up | skip
  case send p n r r' K kind I y live next invite forest =>
    refine (List.mem_append.1 e).elim (fun e => (ih e).imp_right up) fun e => .inl ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 e
    refine ⟨⟨_, _, _, _, rfl⟩, fun key m => ?_⟩
    obtain ⟨W, -, rfl⟩ := List.mem_map.1 m
    exact (nodeKey_form r y _ W).imp_right fun ⟨a, e⟩ => ⟨a, _, _, e⟩
  case answer p y j G ct a member toward _ _ cells =>
    refine (List.mem_append.1 e).elim (fun e => (ih e).imp_right up) fun e => .inr (up ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 e
    obtain ⟨⟨h1, h2⟩, -, v, row, sh, m, h3⟩ := cells z hz
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨name, passed⟩ := h.row_passed hH m
    exact ⟨p, _, y, u, sh, member.named, hu, passed, by rw [h3, name, toward, Local.toward, hu]; rfl⟩
/-- The place binds no more cells under this name. -/
def Ended (st : State T) (tr : List (State T)) (p : Place) (rid : T.Name) : Prop :=
  Passed (st :: tr) rid ∨ ∃ m r, Was (st :: tr) p m r ∧ 2 ≤ r.step ∧ r.rid = rid ∧ r.me.new = true ∧ (st.place p).runs m = none
theorem Trace.wrap_ended (hH : Injective D.H) (h : Trace D C k (st :: tr)) {w rid K u} (e : w ∈ st.logs.wraps) (m : saltOf D p rid K u ∈ w.keys) :
    Ended st tr p rid := by
  rcases h.wrap_from hH e with ⟨-, a⟩ | ⟨q, c, y, x, sh, -, -, passed, rfl⟩
  · simpa [saltOf, hH.eq_iff] using a _ m
  · simp only [saltOf, List.mem_singleton, Key.prf.injEq, hH.eq_iff, Word.salt.injEq] at m
    exact .inl (m.2.1 ▸ passed)
theorem Trace.salt_ended (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hp : D.named p = false) {rid K u} (e : st.Knows D (saltOf D p rid K u)) :
    Ended st tr p rid := by
  rcases h.known_origin hH e with e | ⟨q, m, r, l, a, w, o, e⟩ | ⟨q, m, r, w, h2, hs, e⟩ | ⟨w, hw, -, e⟩ | ⟨_, _, _, _, a, -, -, -, -, e⟩
  · rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;> first | cases hp.symm.trans e | simp [saltOf] at e
  · obtain ⟨-, -, -, -, ⟨c, hc⟩, hh⟩ := (h.fine w).out l a o
    have t : a.tagKey = _ := congrArg Prod.snd hh
    simp [saltOf, hc, t, halves, hH.eq_iff] at e
  · rcases e with e | ⟨hn, K', u', e⟩ | ⟨l, a, o, e⟩
    · simp [saltOf] at e
    · simp only [saltOf, Key.prf.injEq, Key.salts.injEq, hH.eq_iff, Word.salt.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact .inr ⟨m, r, w, h2, rfl, hn, by simpa using fun c => hs (.inl c)⟩
    · have t : a.half = _ := congrArg Prod.fst ((h.fine w).out l a o).2.2.2.2.2
      simp [saltOf, t, halves, hH.eq_iff] at e
  · exact h.wrap_ended hH hw e
  · simp [saltOf, hH.eq_iff] at e
theorem Ended.step {x o rid} (h : Trace D C k (s :: tr)) (c : Can (step D C k x s) (o, s')) (a : Ended s tr p rid) : Ended s' (s :: tr) p rid :=
  a.imp (·.within (List.subset_cons_self _ _)) fun ⟨m, r, w, a, b, d, e⟩ => ⟨m, r, w.tail, a, b, d, (h.step c).dropped (by simp) e (h.run_lt w)⟩
/-- The salt that came with a cell. -/
theorem Trace.cell_ended (hH : Injective D.H) (h : Trace D C k (st :: tr)) {q name j c rid K u} (hp : D.named p = false)
    (e : (st.place q).cells name j = some (c, some (saltOf D p rid K u))) : Ended st tr p rid := by
  revert e
  refine h.onHead nofun (fun s tr ih e => (ih e).imp (·.within (List.subset_cons_self _ _)) fun ⟨m, r, w, a⟩ => ⟨m, r, w.tail, a⟩) ?_
  intro s tr x o s' h ih d e
  refine Ended.step h d ?_
  rcases d.did.cellsBy e with e | ⟨_, _, _, _, _, -, -, -, a⟩
  · exact ih e
  · obtain ⟨w, _, _, wr | wr, m, -⟩ := a _ rfl
    exacts [h.wrap_ended hH wr m, h.salt_ended hH hp (wr _ m)]
/-- A sharing that a place wants comes from a run that has passed the commit point. -/
theorem Trace.wanted (hH : Injective D.H) (h : Trace D C k (st :: tr)) {K u sh g} {X : Finset ℕ} (seat : (st.place p).seat = some (K, u)) (many : K.f + 1 ≤ #X)
    (claims : ∀ j ∈ X, (K, j, D.H (.sheet sh), g) ∈ (st.place p).claims) : Passed (st :: tr) sh.rid := by
  obtain ⟨l, hl, good⟩ := Com.exists_good (h.seat_ok List.mem_cons_self seat).2.2.2 many
  obtain ⟨q, -, e⟩ := (h.claim_true hH List.mem_cons_self (claims l hl)).2 good
  obtain ⟨-, q, m, r, _, w, rows, step, rid, -⟩ := h.stored_sheet hH _ _ _ _ _ e
  exact ⟨q, m, r, _, _, w, rows, rid, by omega⟩
/-- An answer with a tag in the log was sent by a member, with its keys under streams. -/
theorem Trace.answer_sent (hH : Injective D.H) (h : Trace D C k (st :: tr)) {key y o a} (e : (key, D.H (.answer y o a)) ∈ st.logs.tags) :
    ∃ q j, (st.place q).seat = some (y.K, j) ∧ key = y.ct.open q ∧ (∀ ct ∈ a.ct, ∃ x c, y.K.line y.asker = some x ∧ ct = ⟨x.1, .kept q y.K y.asker c⟩) ∧
      ∀ z ∈ a.cells, z.2.2 ∈ st.logs.wraps ∧ ∃ ct ∈ a.ct, ∃ salt, z.2.2 = ⟨.prf ct.secret (D.H (.saltPad y q z.1 ct)), [salt]⟩ := by
  revert e
  refine h.onHead nofun (fun s tr ih e => ih e) ?_
  intro s tr x o' s' h ih c e
  have d := c.did
  rcases d.answers hH e with e | ⟨q, j, G, rfl, member, key', -, tags⟩
  · obtain ⟨q, j, a1, a2, a3, a4⟩ := ih e
    exact ⟨q, j, d.seatKeeps a1, a2, a3, fun z m => ⟨d.before.wraps (a4 z m).1, (a4 z m).2⟩⟩
  · refine ⟨q, j, d.seatKeeps member.seat, key', ?_⟩
    cases d with
    | answer member' toward claims sent cells =>
      simp only [State.tag_tags, State.wrap_tags, State.put_logs, List.map, List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, hH.eq_iff,
        Word.answer.injEq] at tags
      obtain ⟨⟨-, -, -, rfl⟩, -⟩ := tags
      constructor
      · intro ct m
        rw [sent] at m; split at m
        · next c => obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 c.2; cases m; exact ⟨u, _, hu, by rw [toward, Local.toward, hu]; rfl⟩
        · cases m
      · intro z m
        obtain ⟨c, -, v, row, sh, -, h3⟩ := cells z m
        exact ⟨List.mem_append_right _ (List.mem_map_of_mem m), _, by rw [sent, if_pos c]; rfl, _, h3⟩

end KeyMoves
