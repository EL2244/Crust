import KeyMoves.Proof.FactsRows
import KeyMoves.Proof.NodeForm

/-! # What stays unknown -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

/-- The run has not disclosed: it is alive, it has sent the echo of the commit point, it has accepted, or its name was never opened. -/
def Shut (D : Design T) (st : State T) (tr : List (State T)) (p n : ℕ) (r : Run T) : Prop := ((st.place p).runs n).isSome ∨
  (∃ r', Was (st :: tr) p n r' ∧ 7 ≤ r'.step) ∨ (∃ list s, st.past.accepted (D.H (.su r.rid list)) r.me.index = some s) ∨ r.rid ∉ st.past.opened
theorem Trace.shut_alike (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (b : Was (st :: tr) p n r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : Shut D st tr p n r) : Shut D st tr p n r' := by
  obtain ⟨-, e1, -, -, -, e2, -⟩ := h.alike a b h2 h2'
  unfold Shut at *; rwa [e1, e2]
theorem Trace.same_setup (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) {K kind I} (v : r'.invite = .setup K kind I) (i : r'.me.index = r.me.index) : p = q ∧ n = m := by
  obtain ⟨e1, -, -, e2⟩ := h.same_rid hH a b h2 h2' e
  have old {p n} {r : Run T} (f : r.Fine D p n) (v : r.invite = .setup K kind I) : r.me.new = false := by
    have := f.me; rw [v, Invite.invited, mem_roles] at this; cases e : r.me.new <;> simp_all
  have u := old (h.fine a) (e1.trans v); have u' := old (h.fine b) v
  refine e2 ?_
  generalize r.me = x at *; generalize r'.me = y at *; cases x; cases y; simp_all
/-- A run that has accepted has ended. -/
theorem Trace.accepted_ended (h : Trace D C k (st :: tr)) {su j y} (e : st.past.accepted su j = some y) : ∃ p n r list K kind I, Was (st :: tr) p n r ∧
    r.step = 4 ∧ r.invite = .setup K kind I ∧ r.me.index = j ∧ su = D.H (.su r.rid list) ∧ (st.place p).runs n = none := by
  revert e
  refine h.onHead nofun (fun s tr ih e => let ⟨p, n, r, l, K, kind, I, a, b⟩ := ih e; ⟨p, n, r, l, K, kind, I, a.tail, b⟩) ?_
  intro s tr x o s' h ih c e
  rcases c.did.acceptedAt e with e | ⟨p, n, r, l, K, kind, I, a, b⟩
  · obtain ⟨p, n, r, l, K, kind, I, a, b1, b2, b3, b4, b5⟩ := ih e
    exact ⟨p, n, r, l, K, kind, I, a.tail, b1, b2, b3, b4, c.did.run_none b5 (h.run_lt a)⟩
  · exact ⟨p, n, r, l, K, kind, I, (Was.head a).tail, b⟩
theorem Trace.open_stays (hH : Injective D.H) (h : Trace D C k (s :: tr)) {x} (d : Did D C k s x s') (a : Was (s :: tr) p n r) (h2 : 2 ≤ r.step)
    (e : ¬ Shut D s tr p n r) : ¬ Shut D s' (s :: tr) p n r := by
  simp only [Shut, not_or, not_not, Option.not_isSome_iff_eq_none] at e ⊢
  obtain ⟨e1, e2, e3, e4⟩ := e
  have none := d.run_none e1 (h.run_lt a)
  refine ⟨none, fun ⟨r', ⟨s₁, h₁, b⟩, c⟩ => e2 ⟨r', ⟨s₁, (List.mem_cons.1 h₁).resolve_left ?_, b⟩, c⟩, fun ⟨list, y, b⟩ => ?_, d.before.opened e4⟩
  · rintro rfl; cases none.symm.trans b
  · rcases d.acceptedAt b with b | ⟨q, m, r', l, K, kind, I, b1, b2, b3, b4, b5, -⟩
    · exact e3 ⟨list, y, b⟩
    · obtain ⟨rfl, rfl⟩ := h.same_setup hH a (.head b1) h2 (by omega) (Word.su.inj (hH b5)).1 b3 b4
      cases e1.symm.trans b1
theorem Trace.opens (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s (.disclose p n) s') (a : (s.place p).runs n = some r) (h2 : 2 ≤ r.step)
    (h7 : r.step < 7) (none : (s'.place p).runs n = none) (opened : r.rid ∈ s'.past.opened) : ¬ Shut D s' (s :: tr) p n r := by
  have same : s'.past.accepted = s.past.accepted := by cases d; rfl
  simp only [Shut, not_or, not_not, Option.not_isSome_iff_eq_none, same]
  refine ⟨none, fun ⟨r', ⟨s₁, h₁, b⟩, c⟩ => ?_, fun ⟨list, y, b⟩ => ?_, opened⟩
  · rcases List.mem_cons.1 h₁ with rfl | h₁
    · cases none.symm.trans b
    · have := (h.rises ⟨s₁, h₁, b⟩ a).1; omega
  · obtain ⟨q, m, r', l, K, kind, I, b1, b2, b3, b4, b5, b6⟩ := h.accepted_ended b
    obtain ⟨rfl, rfl⟩ := h.same_setup hH (.head a) b1 h2 (by omega) (Word.su.inj (hH b5)).1 b3 b4
    cases a.symm.trans b6

/-- The adversary can form the key from its parts, or from the secrets of named places. -/
def Built (D : Design T) (st : State T) : Key T → Prop
  | .own _ | .common | .stray .. => True
  | .kept p K j _ => D.named p = true ∨ ∃ x ∈ K.line j, D.named x.1 = true
  | .seed p _ | .salts p => D.named p = true
  | .prf a _ => st.Knows D a
  | .both a b => st.Knows D a ∧ st.Knows D b
theorem knows_iff {key} : st.Knows D key ↔ key ∈ st.logs.shown ∨ Built D st key := by cases key <;> simp [State.Knows, knows, Built]
theorem Before.built (h : Before s s') {key} (e : Built D s key) : Built D s' key := by
  cases key <;> first | exact e | exact h.knows e | exact e.imp h.knows h.knows
/-- Where a known key comes from. -/
theorem Trace.known_origin (hH : Injective D.H) (h : Trace D C k (st :: tr)) {key} (e : st.Knows D key) : Built D st key ∨
    (∃ p n r l a, Was (st :: tr) p n r ∧ r.out l = some a ∧ (key = a.ct.secret ∨ key = a.tagKey)) ∨
    (∃ p n r, Was (st :: tr) p n r ∧ 2 ≤ r.step ∧ ¬ Shut D st tr p n r ∧
      (key = .seed p n ∨ (r.me.new = true ∧ ∃ K u, key = saltOf D p r.rid K u) ∨ ∃ l a, r.out l = some a ∧ key = a.half)) ∨
    (∃ w ∈ st.logs.wraps, st.Knows D w.stream ∧ key ∈ w.keys) ∨
    ∃ su j x U a, su ∈ st.past.admitted ∧ st.past.accepted su j = some x ∧ U ∈ (D.forest x.K x.kind x.L).family ∧ ¬ x.K.bad D ∩ x.L ⊆ U ∧
      (key = .prf a (D.H (.down x.rid U)) ∨ key = .prf a (D.H (.top x.rid U))) := by
  revert e
  refine h.onHead (fun e => .inl ((knows_iff.1 e).resolve_left nofun)) (fun s tr ih e => (ih e).imp_right (.imp ?_ (.imp_left ?_))) ?_
  · exact fun ⟨p, n, r, l, a, w, b⟩ => ⟨p, n, r, l, a, w.tail, b⟩
  · exact fun ⟨p, n, r, w, h2, b, c⟩ => ⟨p, n, r, w.tail, h2, fun e => b (e.imp_right (.imp_left fun ⟨r', w', e⟩ => ⟨r', w'.stay, e⟩)), c⟩
  intro s tr x o s' h ih c e
  have d := c.did; have up := (h.step c).earlier hH (s := s) (by simp)
  by_cases old : s.Knows D key
  · exact (ih old).imp d.before.built (.imp (fun ⟨p, n, r, l, a, w, b⟩ => ⟨p, n, r, l, a, w.tail, b⟩)
      (.imp (fun ⟨p, n, r, w, h2, b, c⟩ => ⟨p, n, r, w.tail, h2, h.open_stays hH d w h2 b, c⟩)
      (.imp (fun ⟨w, a, b, c⟩ => ⟨w, up.wraps a, up.knows b, c⟩) fun ⟨su, j, y, U, a, b, c, f⟩ => ⟨su, j, y, U, a, up.admitted b, up.accepted _ _ _ c, f⟩)))
  refine (knows_iff.1 e).symm.imp_right fun e => ?_
  replace e := (d.shown e).resolve_left fun e => old (knows_iff.2 (.inl e))
  cases e with
  | coins live _ out => exact .inl ⟨_, _, _, _, _, (Was.head live.run).tail, out, .inl rfl⟩
  | tagKey live out => exact .inl ⟨_, _, _, _, _, (Was.head live.run).tail, out, .inr rfl⟩
  | half _ run low high _ out gone opened =>
    exact .inr (.inl ⟨_, _, _, (Was.head run).tail, low, h.opens hH d run low high gone opened, .inr (.inr ⟨_, _, out, rfl⟩)⟩)
  | early _ run low high mem gone opened =>
    refine .inr (.inl ⟨_, _, _, (Was.head run).tail, low, h.opens hH d run low high gone opened, ?_⟩)
    unfold Run.early at mem; split at mem
    · cases mem
    · split at mem
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 mem; exact .inr (.inl ⟨‹_›, _, u, rfl⟩)
      · exact .inl (List.mem_singleton.1 mem)
  | unwrap sent knows mem => exact .inr (.inr (.inl ⟨_, up.wraps sent, up.knows knows, mem⟩))
  | seed admits family _ bad =>
    obtain ⟨K, sits⟩ := admits.sits
    obtain ⟨a, form⟩ := (h.node_form hH admits family).resolve_left old
    exact .inr (.inr (.inr ⟨_, _, _, _, a, up.admitted (h.admitted List.mem_cons_self admits.setup admits.admitted),
      up.accepted _ _ _ (h.setup_ok hH admits.setup sits.seat).2, family, bad, form⟩))

theorem nodeKey_form (r : Run T) (y : Layout) (d : ℕ) (W : Finset ℕ) : r.nodeKey D y (fun _ => .own 0) d W = .own 0 ∨
    ∃ a, r.nodeKey D y (fun _ => .own 0) d W = .prf a (D.H (.down r.rid W)) ∨ r.nodeKey D y (fun _ => .own 0) d W = .prf a (D.H (.top r.rid W)) := by
  cases d with
  | zero => exact .inl rfl
  | succ d =>
    unfold Run.nodeKey; split
    · exact .inl rfl
    · split
      · exact .inr ⟨_, .inl rfl⟩
      · exact .inr ⟨_, .inr rfl⟩
/-- The forms of known keys. -/
theorem Trace.known_form (hH : Injective D.H) (h : Trace D C k (st :: tr)) {key} (e : st.Knows D key) : Built D st key ∨
    (∃ p K j c, key = .kept p K j c) ∨ key = .own 0 ∨ (∃ a v nc i j ct, key = .prf a (D.H (.tagKey v nc i j ct))) ∨
    (∃ a rid W, key = .prf a (D.H (.down rid W)) ∨ key = .prf a (D.H (.top rid W))) ∨
    (∃ p n r, Was (st :: tr) p n r ∧ 2 ≤ r.step ∧ ¬ Shut D st tr p n r ∧
      (key = .seed p n ∨ (r.me.new = true ∧ ∃ K u, key = saltOf D p r.rid K u) ∨ ∃ a l ct, key = .prf a (D.H (.half r.invite (p, n) r.me l ct)))) ∨
    ∃ p K u c y name ct rid, u ∈ K.all ∧ st.Knows D (.prf (.kept p K u c) (D.H (.saltPad y p name ct))) ∧ key = saltOf D p rid K u := by
  refine (h.known_origin hH e).imp_right ?_
  rintro (⟨p, n, r, l, a, w, o, e⟩ | ⟨p, n, r, w, h2, hs, e⟩ | ⟨w, hw, kn, e⟩ | ⟨_, _, _, _, a, -, -, -, -, e⟩)
  · obtain ⟨-, -, -, -, ⟨c, hc⟩, hh⟩ := (h.fine w).out l a o
    rcases e with rfl | rfl
    · exact .inl ⟨_, _, _, _, hc⟩
    · exact .inr (.inr (.inl ⟨_, _, _, _, _, _, congrArg Prod.snd hh⟩))
  · refine .inr (.inr (.inr (.inr (.inl ⟨p, n, r, w, h2, hs, e.imp_right (.imp_right ?_)⟩))))
    rintro ⟨l, a, o, rfl⟩
    exact ⟨_, _, _, congrArg Prod.fst ((h.fine w).out l a o).2.2.2.2.2⟩
  · rcases h.wrap_origin hw with ⟨p, n, r, l, -, -, ⟨-, -, K, kind, I, -, -, e'⟩ | ⟨old, new, -, e'⟩⟩ | ⟨p, K, j, y, name, c, rid, x, -, -, -, hl, rfl⟩
    · cases e'
      obtain ⟨W, -, rfl⟩ := List.mem_map.1 e
      rcases nodeKey_form (D := D) r (D.forest K kind r.sets.1) _ W with e | ⟨a, e⟩
      · exact .inr (.inl e)
      · exact .inr (.inr (.inr (.inl ⟨a, _, _, e⟩)))
    · simp at e'
    · exact .inr (.inr (.inr (.inr (.inr ⟨p, K, _, c, y, name, _, rid, Com.mem_all_of_line hl, kn, List.mem_singleton.1 e⟩))))
  · exact .inr (.inr (.inr (.inl ⟨a, _, _, e⟩)))

theorem Trace.key_hidden (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (hs : Shut D st tr p n r)
    {l} (hc : l ∈ r.cast) (hp : l ∈ r.invite.peers r.me) (hl : r.Good D l) : ¬ st.Knows D (r.key D l) := by
  have f := h.fine a
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((f.outs l).2 hp)
  obtain ⟨t, -, -, -, ht, -⟩ := f.task h2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((ht l hc).2 hp)
  obtain ⟨-, -, -, ⟨z, hz, -⟩, ⟨c, hc⟩, hh⟩ := f.out l x hx
  have e : x.half = .prf x.ct.secret (D.H (.half r.invite (p, n) r.me l x.ct)) := congrArg Prod.fst hh
  have half : ¬ st.Knows D x.half := by
    rw [e]; intro e
    rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', w, h2', hs', e⟩ | e
    · exact h.kept_hidden hH f.named (mem_sdiff.2 ⟨Com.mem_all_of_line hz, hl⟩) (hc ▸ e)
    any_goals (simp [saltOf, hH.eq_iff] at e; done)
    simp only [saltOf, hH.eq_iff, reduceCtorEq, Key.prf.injEq, and_false, exists_false, false_or, Word.half.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, _, -, -, ⟨rfl, rfl⟩, -⟩ := e
    exact hs' (h.shut_alike a w h2 h2' hs)
  have one : ¬ st.Knows D (.prf x.half (D.H (.pair r.me l r.rid y.ct))) := fun e => by
    rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;> first | exact half e | simp [saltOf, hH.eq_iff] at e
  have both (u v : Key T) (e : st.Knows D (.both u v)) : st.Knows D u ∧ st.Knows D v := by
    rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;> first | exact e | simp [saltOf] at e
  simp only [Run.key, hx, hy]
  split
  · exact fun e => one (both _ _ e).1
  · exact fun e => one (both _ _ e).2
theorem Trace.seed_hidden (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (hs : Shut D st tr p n r) :
    ¬ st.Knows D (.seed p n) := by
  intro e
  rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', w, h2', hs', e⟩ | e
  · cases (h.fine a).named.symm.trans e
  any_goals (simp [saltOf] at e; done)
  simp only [saltOf, reduceCtorEq, exists_false, and_false, or_false, Key.seed.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact hs' (h.shut_alike a w h2 h2' hs)
/-- A known salt of an honest place is a salt toward a line of `C`, or its run has disclosed. -/
theorem Trace.salt_known (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hp : D.named p = false) {rid K u} (e : st.Knows D (saltOf D p rid K u)) :
    u ∈ K.bad D ∨ ∃ n r, Was (st :: tr) p n r ∧ 2 ≤ r.step ∧ r.rid = rid ∧ r.me.new = true ∧ ¬ Shut D st tr p n r := by
  rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', w, h2', hs', e⟩ | ⟨q, K', u', c, y, name, ct, rid', hu, kn, e⟩
  · rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;> first | cases hp.symm.trans e | simp [saltOf] at e
  any_goals (simp [saltOf, hH.eq_iff] at e; done)
  · simp only [saltOf, hH.eq_iff, reduceCtorEq, Key.prf.injEq, and_false, exists_false, false_or, or_false, Key.salts.injEq, Word.salt.injEq] at e
    obtain ⟨hn, _, _, rfl, rfl, -⟩ := e
    exact .inr ⟨m, r', w, h2', rfl, hn, hs'⟩
  · simp only [saltOf, hH.eq_iff, Key.prf.injEq, Key.salts.injEq, Word.salt.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine .inl (by_contra fun hb => ?_)
    rcases h.known_form hH kn with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;>
      first | exact h.kept_hidden hH hp (mem_sdiff.2 ⟨hu, hb⟩) e | simp [saltOf, hH.eq_iff] at e

end KeyMoves
