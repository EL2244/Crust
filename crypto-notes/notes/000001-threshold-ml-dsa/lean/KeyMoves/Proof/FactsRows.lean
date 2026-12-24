import KeyMoves.Proof.FactsRepair

/-! # Hashes of cells, passed runs and stored sharings -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem mem_binds {new : Com T} {row y} : y ∈ (r.binds D p new row).map (·.2) ↔
    ∃ u, u ∈ new.all.erase r.me.index ∧ y = (saltOf D p r.rid new u, poly row ((D.at p).pt u)) := by
  simp only [Run.binds, List.map_map, List.mem_map, mem_rising, Function.comp, eq_comm]
/-- The cells under honest hashes are those of the rows of new parties, and each such cell is there. -/
theorem Trace.bound_iff (hH : Injective D.H) (h : Trace D C k (st :: tr)) {y : Key T × Cell T} : y ∈ st.bound ↔ ∃ p n r old new u, Was (st :: tr) p n r ∧
    r.Rows old new ∧ r.step = 4 ∧ r.me.new = true ∧ u ∈ new.all.erase r.me.index ∧ y = (saltOf D p r.rid new u, poly r.row ((D.at p).pt u)) := by
  refine h.onHead ⟨nofun, ?_⟩ (fun s tr ih => ih.trans ?_) ?_
  · rintro ⟨p, n, r, _, _, _, ⟨s, hs, e⟩, -⟩; cases List.mem_singleton.1 hs; cases e
  · exact ⟨fun ⟨p, n, r, a, b, c, w, e⟩ => ⟨p, n, r, a, b, c, w.tail, e⟩, fun ⟨p, n, r, a, b, c, w, e⟩ => ⟨p, n, r, a, b, c, w.stay, e⟩⟩
  intro s tr x o s' h ih c
  have mono := ((h.step c).earlier hH (s := s) (by simp)).bound.subset
  constructor
  · intro e
    by_cases old : y ∈ s.bound
    · obtain ⟨p, n, r, a, b, c, w, e⟩ := ih.1 old; exact ⟨p, n, r, a, b, c, w.tail, e⟩
    rcases c.did.boundBy with e' | ⟨p, n, r, a, b, run, rows, step, me, e'⟩ <;> rw [e'] at e
    · exact (old e).elim
    · obtain ⟨u, hu, e⟩ := mem_binds.1 ((List.mem_append.1 e).resolve_left old)
      exact ⟨p, n, r, a, b, u, .head run, rows, step, me, hu, e⟩
  · rintro ⟨p, n, r, a, b, u, ⟨s₁, h₁, run⟩, rows, step, me, e⟩
    rcases List.mem_cons.1 h₁ with rfl | h₁
    · rcases c.did.binds run rows step me with e' | e'
      · exact mono (ih.2 ⟨p, n, r, a, b, u, .head e', rows, step, me, e⟩)
      · rw [e']; exact List.mem_append_right _ (mem_binds.2 ⟨u, e⟩)
    · exact mono (ih.2 ⟨p, n, r, a, b, u, ⟨s₁, h₁, run⟩, rows, step, me, e⟩)
theorem Trace.own_seals (h : Trace D C k tr) (a : Was tr p n r) {old new} (e : r.Rows old new) (h4 : 4 ≤ r.step) (hn : r.me.new = true) :
    (r.me.index, (rising (new.all.erase r.me.index)).map fun u => (u, Seal.honest (saltOf D p r.rid new u))) ∈ r.seals ∧ r.row.length = new.f + 1 := by
  refine h.onRun (P := fun r => r.Rows old new → 4 ≤ r.step → r.me.new = true →
    (r.me.index, (rising (new.all.erase r.me.index)).map fun u => (u, Seal.honest (saltOf D p r.rid new u))) ∈ r.seals ∧ r.row.length = new.f + 1)
    a (fun r h _ _ => by omega) ?_ e h4 hn
  intro s pre x r r' _ _ _ next ih e h4 hn
  cases next <;> dsimp only at h4 hn <;> first | omega | exact ih e (by omega) hn | skip
  case roots h _ _ => exact (e.not_setup h).elim
  case bindNew rows _ len => cases (rows.unique e).2; exact ⟨by simp [Run.binds], len⟩
  case bindOld h _ => simp [h] at hn
  case openCoin own _ => exact (ih e (by omega) hn).imp_left (own hn _)
theorem Trace.seals_listed (h : Trace D C k tr) (a : Was tr p n r) {old new} (e : r.Rows old new) (h5 : 5 ≤ r.step) :
    ∃ hash : ℕ → ℕ → Seal T, r.seals = listed r.sets.2 fun j => listed (new.all.erase j) (hash j) := by
  refine h.onRun (P := fun r => r.Rows old new → 5 ≤ r.step → ∃ hash : ℕ → ℕ → Seal T, r.seals = listed r.sets.2 fun j => listed (new.all.erase j) (hash j))
    a (fun r h _ _ => by omega) ?_ e h5
  intro s pre x r r' _ _ _ next ih e h5
  cases next <;> dsimp only at h5 <;> first | omega | exact ih e (by omega) | skip
  case openCoin rows list _ _ _ => cases (rows.unique e).2; exact ⟨_, list⟩

/-! ## Passed runs -/
theorem Trace.got_out (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) (g : r.Good D r'.me) (ne : r'.me ≠ r.me) (nn : ¬ (r'.me.new = true ∧ r.me.new = true)) :
    ∃ x, r.got r'.me = some x ∧ r'.out r.me = some x := by
  obtain ⟨e1, e2, e3, -⟩ := h.same_rid hH a b h2 h2' e
  obtain ⟨t, -, -, -, cast, -⟩ := (h.fine a).task h2
  obtain ⟨t', -, -, me, -⟩ := (h.fine b).task h2'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((cast r'.me (by simpa only [Run.cast, Run.sets, e3] using me)).2 (mem_peers.2 ⟨e1 ▸ (h.fine b).me, ne, nn⟩))
  obtain ⟨q', m', r₁, w, -, -, list, out⟩ := h.got_good hH a hx g
  have list' : (r'.me, (q, m)) ∈ r.list := e2 ▸ ((h.fine b).list (by omega)).2.2
  cases List.inj_on_of_nodup_map ((h.fine a).list (by omega)).1 list list' rfl
  refine ⟨x, hx, ?_⟩
  rcases le_total r₁.step r'.step with le | le
  · rw [(h.grows w b le).out, out]
  · rw [← (h.grows b w le).out, out]
/-- Two peers outside `C` hold one run key. -/
theorem Trace.keys_meet (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r.rid = r'.rid) (g : r.Good D r'.me) (g' : r'.Good D r.me) (ne : r'.me ≠ r.me) (nn : ¬ (r'.me.new = true ∧ r.me.new = true)) :
    r.key D r'.me = r'.key D r.me := by
  obtain ⟨x, x1, x2⟩ := h.got_out hH a b h2 h2' e g ne nn
  obtain ⟨y, y1, y2⟩ := h.got_out hH b a h2' h2 e.symm g' ne.symm (fun h => nn h.symm)
  simp only [Run.key, x1, x2, y1, y2, e]
  generalize r.me = i at *; generalize r'.me = j at *
  obtain ⟨_ | _, i⟩ := i <;> obtain ⟨_ | _, j⟩ := j <;> simp at ne nn ⊢
  rcases lt_trichotomy i j with l | l | l
  · simp [l, l.not_gt]
  · exact (ne l.symm).elim
  · simp [l, l.not_gt]
/-- An honest old party has passed the commit point under this name. -/
def Passed (tr : List (State T)) (rid : T.Name) : Prop := ∃ p n r old new, Was tr p n r ∧ r.Rows old new ∧ r.rid = rid ∧ 8 ≤ r.step
theorem Trace.commit_point (h : Trace D C k tr) (a : Was tr p n r) (h8 : 8 ≤ r.step) : ∃ s pre r₀, Trace D C k (s :: pre) ∧ s :: pre <:+ tr ∧
    (s.place p).runs n = some r₀ ∧ r₀.step = 7 ∧ r₀.me.new = false ∧ ∀ l ∈ r₀.others ++ roles ∅ r₀.sets.2, r₀.Hears D s 6 l .empty := by
  refine h.onRun (P := fun r => 8 ≤ r.step → _) a (fun r h _ => by omega) ?_ h8
  intro s pre x r r' h sub live next ih h8
  cases next <;> dsimp only at h8 <;> first | omega | exact ih (by omega) | skip
  case openShare step _ me heard => exact ⟨s, pre, r, h, sub, live.run, step, me, heard⟩
/-- In a passed run each role outside `C` has reached the commit point on one transcript, and it shares its run key with each old role outside `C`. -/
theorem Trace.passed (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) {old new} (e : r.Rows old new) (h8 : 8 ≤ r.step) :
    r.me.new = false ∧ old.setting.profile = new.setting.profile ∧ ∃ who : Role → ℕ × ℕ × Run T, (∀ l ∈ r.cast, r.Good D l →
      Was tr (who l).1 (who l).2.1 (who l).2.2 ∧ (who l).2.2.me = l ∧ (who l).2.2.step = 7 ∧ (who l).2.2.rid = r.rid ∧ (who l).2.2.th = r.th) ∧
    ∀ i ∈ r.cast, ∀ l ∈ r.cast, r.Good D i → r.Good D l → i.new = false → i ≠ l → (who i).2.2.key D l = (who l).2.2.key D i := by
  obtain ⟨s, pre, r₀, h₀, sub, run, step, me, heard⟩ := h.commit_point a h8
  have w₀ : Was tr p n r₀ := (Was.head run).within sub.subset
  have g := h.grows w₀ a (by omega)
  obtain ⟨task, rid⟩ := g.two (by omega)
  have th := (g.seven (by omega)).2
  have : ∀ l, ∃ z : ℕ × ℕ × Run T, l ∈ r.cast → r.Good D l → Was tr z.1 z.2.1 z.2.2 ∧ z.2.2.me = l ∧ z.2.2.step = 7 ∧ z.2.2.rid = r.rid ∧ z.2.2.th = r.th := by
    intro l
    by_cases hl : l ∈ r.cast ∧ r.Good D l ∧ l ≠ r₀.me
    · obtain ⟨cast, good, ne⟩ := hl
      have : l ∈ r₀.others ++ roles ∅ r₀.sets.2 := by
        simp only [Run.cast, Run.sets, task, mem_roles] at cast
        simp only [List.mem_append, mem_others, mem_roles, Run.sets]
        cases e : l.new <;> simp_all
      obtain ⟨q, m, r', w, e1, e2, e3, sent, -⟩ := h₀.hears hH run (by omega) (by simpa only [Run.Good, g.invite] using good) (heard l this)
      refine ⟨(q, m, r'), fun _ _ => ⟨w.within sub.subset, e1, ?_, e2.trans rid.symm, e3.trans th.symm⟩⟩
      simp only [Run.Sent] at sent; simp at sent; tauto
    · exact ⟨(p, n, r₀), fun a b => ⟨w₀, by_contra fun c => hl ⟨a, b, Ne.symm c⟩, step, rid.symm, th.symm⟩⟩
  choose who hw using this
  have inv {l} (a' : l ∈ r.cast) (b : r.Good D l) := h.same_rid hH a (hw l a' b).1 (by omega) (by rw [(hw l a' b).2.2.1]; omega) (hw l a' b).2.2.2.1.symm
  refine ⟨g.me ▸ me, ?_, who, hw, fun i hi l hl gi gl ni ne => ?_⟩
  · have f := h.fine a
    obtain ⟨key, t, -, size⟩ := f.rows_task (by omega) e
    obtain ⟨_, _, _, _, e'⟩ := id e
    have adm : new.Admissible D := by simpa [e', Invite.side] using f.sides true
    obtain ⟨u, hu, good⟩ := Com.exists_good adm (Q := r.sets.2) (by have := adm.1.le_threshold; omega)
    have c : (⟨true, u⟩ : Role) ∈ r.cast := mem_roles.2 hu
    have good' : r.Good D ⟨true, u⟩ := by simpa [Run.Good, e', Invite.side] using good
    obtain ⟨w, e1, e2, -⟩ := hw _ c good'
    obtain ⟨i1, -, i2, -⟩ := inv c good'
    obtain ⟨key', t', -⟩ := (h.fine w).rows_task (by omega) ⟨_, _, _, _, i1.symm.trans e'⟩
    have h1 := f.home; have h2 := (h.fine w).home
    rw [← i1, e1] at h2; rw [g.me, me] at h1; rw [← i2, t, ← h1, ← h2, e'] at t'
    simp only [Option.some.injEq, Task.rows.injEq] at t'; exact t'.2.2.2
  · obtain ⟨w, e1, e2, e3, -⟩ := hw i hi gi
    obtain ⟨w', e1', e2', e3', -⟩ := hw l hl gl
    have := h.keys_meet hH w w' (by omega) (by omega) (e3.trans e3'.symm) (by simpa only [Run.Good, ← (inv hi gi).1, e1'] using gl)
      (by simpa only [Run.Good, ← (inv hl gl).1, e1] using gi) (by rw [e1, e1']; exact ne.symm) (by simp [e1, ni])
    rwa [e1, e1'] at this

/-- The sheet is that of a run in which an old party has passed the offset. -/
def FromRun (tr : List (State T)) (K : Com T) (sh : Sheet T) : Prop := sh.new = K ∧ ∃ q m r P, Was tr q m r ∧ r.Rows sh.old K ∧ r.step = 10 ∧ r.rid = sh.rid ∧
  r.task = some (.rows r.sets.1 sh.set sh.key P) ∧ r.seals = sh.seals ∧ r.coin = sh.coin ∧ r.rows = sh.rows ∧ r.offset = sh.offset
theorem FromRun.within {tr' K sh} (a : FromRun tr K sh) (h : tr ⊆ tr') : FromRun tr' K sh :=
  let ⟨e, q, m, r, P, w, b⟩ := a; ⟨e, q, m, r, P, w.within h, b⟩
theorem Trace.store_from (hH : Injective D.H) (h : Trace D C k (s :: tr)) {G K sh Q} (gen : (s.place p).gen = some G) (live : s.Live D p n r) (step : r.step = 7)
    (rows : r.Rows sh.old K) (size : sh.old.threshold ≤ #Q) (heard : ∀ i ∈ Q, r.Hears D s 10 ⟨false, i⟩ (.vec sh.offset))
    (sheet : sh = ⟨r.rid, sh.old, K, r.sets.2, r.seals, r.coin, r.rows, sh.offset, G.key⟩) : FromRun (s :: tr) K sh := by
  have w : Was (s :: tr) p n r := .head live.run
  obtain ⟨_, _, _, _, e'⟩ := id rows
  have adm : sh.old.Admissible D := by simpa [e', Invite.side] using (h.fine w).sides false
  obtain ⟨i, hi, good⟩ := Com.exists_good adm (Q := Q) (by have := adm.1.le_threshold; omega)
  obtain ⟨q, m, r', w', -, rid, th, sent, -⟩ := h.hears hH live.run (by omega) (l := ⟨false, i⟩) (by simpa [Run.Good, e', Invite.side] using good) (heard i hi)
  have ten : r'.step = 10 ∧ sh.offset = r'.offset := by simp only [Run.Sent] at sent; simp at sent; tauto
  obtain ⟨i1, -, i2, -⟩ := h.same_rid hH w w' (by omega) (by omega) rid.symm
  obtain ⟨-, u1, u2, u3⟩ := (h.same_th hH w w' (by omega) (by omega) th.symm).2 (by omega)
  obtain ⟨g, t, -⟩ := (h.fine w).rows_task (by omega) rows
  obtain ⟨G', a, b⟩ := h.run_key w t
  cases gen.symm.trans a
  have sets : r'.sets = r.sets := by simp only [Run.sets, i2]
  refine ⟨by rw [sheet], q, m, r', (D.home p).1.profile, w', ⟨_, _, _, _, i1.symm.trans e'⟩, ten.1, ?_, ?_, ?_, ?_, ?_, ten.2.symm⟩ <;> rw [sheet]
  exacts [rid, by rw [← i2, sets, t, b], u1.symm, u2.symm, u3.symm]
theorem Trace.stored_sheet (hH : Injective D.H) (h : Trace D C k (st :: tr)) :
    ∀ p K j g sh, (p, K, j, D.H (.sheet sh), g) ∈ st.past.stored → FromRun (st :: tr) K sh := by
  refine h.onHead nofun (fun s tr ih p K j g sh e => (ih p K j g sh e).within (List.subset_cons_self _ _)) ?_
  intro s tr x o s' h ih c p K j g sh e
  refine FromRun.within ?_ (List.subset_cons_self _ _)
  rcases c.did.keeps with ⟨q, K', j', G, y, kp, -⟩ | ⟨e', -⟩
  swap; · exact ih p K j g sh (e' ▸ e)
  have seat := kp.seat h
  obtain ⟨e1, -, e2⟩ := kp
  rw [e1] at e
  rcases List.mem_cons.1 e with e | e
  swap; · exact ih p K j g sh e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, name, rfl⟩ := e
  rcases e2 with ⟨-, -, first, e, -⟩ | ⟨gen, -, -, row, sh', rfl, -, ⟨n, r, Q, live, step, rows, -, -, size, heard, sheet⟩ | ⟨-, X, many, claims⟩⟩
  · obtain ⟨_, _, -, b, -, e', -⟩ := h.first_point hH List.mem_cons_self first
    cases hH (name.trans (e.trans e'))
  · cases hH name
    exact h.store_from hH gen live step rows size heard sheet
  · cases hH name
    obtain ⟨l, hl, good⟩ := Com.exists_good (h.seat_ok List.mem_cons_self seat).2.2.2 many
    obtain ⟨q, -, e⟩ := (h.claim_true hH List.mem_cons_self (claims l hl)).2 good
    exact ih _ _ _ _ _ e
/-- A stored row comes from a passed run, whose transcript fixes the sheet. -/
theorem Trace.stored_row (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {name v row sh K j G} (e : (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows)
    (hK : (s.place p).seat = some (K, j)) (hG : (s.place p).gen = some G) : name = D.H (.sheet sh) ∧ v = sh.offset + (row 0).1 ∧ sh.new = K ∧ sh.key = G.key ∧
    ∃ q m r P, Was tr q m r ∧ r.Rows sh.old K ∧ r.step = 10 ∧ r.rid = sh.rid ∧ r.task = some (.rows r.sets.1 sh.set sh.key P) ∧
      r.seals = sh.seals ∧ r.coin = sh.coin ∧ r.rows = sh.rows ∧ r.offset = sh.offset := by
  obtain ⟨K', j', G', a, b, stored, ⟨e, -⟩ | ⟨_, _, e, key⟩⟩ := h.rows_stored hH hs e
  · cases e
  cases hK.symm.trans a; cases hG.symm.trans b; cases e
  obtain ⟨post, pre, rfl⟩ := List.append_of_mem hs
  have := ((h.suffix (List.suffix_append _ _) nofun).stored_sheet hH _ _ _ _ _ stored).within (List.subset_append_right post _)
  exact ⟨rfl, rfl, this.1, key, this.2⟩

end KeyMoves
