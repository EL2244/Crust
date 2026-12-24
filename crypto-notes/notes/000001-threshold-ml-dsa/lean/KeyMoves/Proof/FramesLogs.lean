import KeyMoves.Proof.FramesHeld
import KeyMoves.Proof.Members

/-! # What one step does to runs, logs and bound cells -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {s s' : State T} {x : Act T} {p q n : ℕ} {r r' : Run T}

theorem putRun_runs {m r₀} (e : ((s.putRun p n r₀).place q).runs m = some r) : (s.place q).runs m = some r ∨ q = p ∧ m = n ∧ r₀ = some r := by
  rw [State.putRun_place] at e; split at e
  · subst q; simp only [update_apply] at e; split at e
    · exact .inr ⟨rfl, ‹_›, e⟩
    · exact .inl e
  · exact .inl e
theorem putRun_run {r₀} : ((s.putRun p n r₀).place p).runs n = r₀ := by simp
theorem Did.runCases (d : Did D C k s x s') (e : (s'.place p).runs n = some r') : (s.place p).runs n = some r' ∨
    (r'.step = 0 ∧ n = (s.place p).count ∧ s.Sits D p (r'.invite.side r'.me.new) r'.me.index) ∨ ∃ r, s.Live D p n r ∧ r.Next D s p n x r' := by
  refine Or.elim (a := (s'.place p).runs = (s.place p).runs) ?_ (fun h => .inl (h ▸ e)) id
  cases d <;> first
    | exact .inl rfl
    | exact .inl (put_keep (·.runs) rfl)
    | (refine .inr ?_; rcases putRun_runs e with e | ⟨rfl, rfl, c⟩; exact .inl e; cases c <;> exact .inr (.inr ⟨_, ‹_›, ‹_›⟩))
    | skip
  case invite _ v new j point r sits _ _ _ _ _ run =>
    refine put_or (·.runs) fun e' => ?_
    subst e' run; simp only [State.sign_place, State.put_self, update_apply] at e; split at e
    · cases e; exact .inr (.inl ⟨rfl, ‹_›, sits⟩)
    · exact .inl e
  case openCoins _ m l r r₁ a live next out =>
    refine put_or (·.runs) fun e' => ?_
    subst e'; simp only [State.show_place, State.put_self, update_apply] at e; split at e
    · cases e; subst n; exact .inr (.inr ⟨_, live, next⟩)
    · exact .inl e
  all_goals refine put_or (·.runs) fun e' => ?_
  all_goals subst e'; simp only [State.sign_place, State.withRow, State.put_self, update_apply] at e
  case erase => cases e
  case restart => cases e
  all_goals split at e <;> first | cases e | exact .inl e

theorem Did.boundBy (d : Did D C k s x s') : s'.bound = s.bound ∨ ∃ p n r old new, (s'.place p).runs n = some r ∧ r.Rows old new ∧ r.step = 4 ∧
    r.me.new = true ∧ s'.bound = s.bound ++ (r.binds D p new r.row).map (·.2) := by
  cases d <;> first | exact .inl rfl | skip
  case bindNew p n seeds got r r' old new live next rows me =>
    cases next
    · exact .inr ⟨p, n, _, old, new, putRun_run, rows, rfl, me, rfl⟩
    · simp_all
theorem Did.bind_inv {seeds got} (d : Did D C k s (.bind p n seeds got) s') : ∃ r r', s.Live D p n r ∧ (s'.place p).runs n = some r' ∧
    (r.me.new = false ∨ ∃ old new, r.Rows old new ∧ s'.bound = s.bound ++ (r.binds D p new r'.row).map (·.2)) := by
  cases d
  · exact ⟨_, _, ‹_›, putRun_run, .inr ⟨_, _, ‹_›, rfl⟩⟩
  · exact ⟨_, _, ‹_›, putRun_run, .inl ‹_›⟩
theorem Did.binds (d : Did D C k s x s') (e : (s'.place p).runs n = some r') {old new} (rows : r'.Rows old new) (step : r'.step = 4) (me : r'.me.new = true) :
    (s.place p).runs n = some r' ∨ s'.bound = s.bound ++ (r'.binds D p new r'.row).map (·.2) := by
  rcases d.runCases e with e | ⟨e, -⟩ | ⟨r, live, next⟩
  · exact .inl e
  · omega
  cases next <;> try (simp at step; done)
  case openCoins h _ _ => simp at step; omega
  case roots h _ _ => exact (rows.not_setup h).elim
  case bindOld h _ => simp [h] at me
  case bindNew =>
    obtain ⟨r₁, r₂, live', e', h⟩ := d.bind_inv
    cases live.run.symm.trans live'.run; cases e.symm.trans e'
    rcases h with h | ⟨_, _, rows', h⟩
    · simp [h] at me
    · cases (rows.unique rows').2; exact .inr h

theorem Run.nodeKey_step (r : Run T) (c : ℕ) (y : Layout) (came) (d : ℕ) : ({ r with step := c } : Run T).nodeKey D y came d = r.nodeKey D y came d := by
  induction d with
  | zero => rfl
  | succ d ih => funext W; simp only [Run.nodeKey, ih]; rfl
theorem Did.wrapsBy (d : Did D C k s x s') {w} (e : w ∈ s'.logs.wraps) : w ∈ s.logs.wraps ∨
    (∃ p n r K kind I j, (s'.place p).runs n = some r ∧ r.step = 3 ∧ r.invite = .setup K kind I ∧ j ∈ r.sets.1 ∧ w = r.partFor D (D.forest K kind r.sets.1) j) ∨
    ∃ p j G y name c rid z, s.Member D p y.K j G ∧ y.asker ≠ j ∧ y.K.line y.asker = some z ∧
      w = ⟨.prf (.kept p y.K y.asker c) (D.H (.saltPad y p name ⟨z.1, .kept p y.K y.asker c⟩)), [saltOf D p rid y.K y.asker]⟩ := by
  cases d <;> first | exact .inl e | skip
  case send p n r r' K kind I y live next invite forest =>
    refine (List.mem_append.1 e).imp_right fun e => .inl ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 e
    cases next; subst forest
    exact ⟨p, n, _, K, kind, I, j, putRun_run, rfl, invite, mem_rising.1 (List.mem_filter.1 hj).1, by simp only [Run.partFor, Run.nodeKey_step]; rfl⟩
  case answer p y j G ct a member toward _ _ cells =>
    refine (List.mem_append.1 e).imp_right fun e => .inr ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 e
    obtain ⟨⟨h1, h2⟩, -, v, row, sh, -, h3⟩ := cells z hz
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨p, j, G, y, z.1, _, sh.rid, u, member, h1, hu, by rw [h3, toward, Local.toward, hu]; rfl⟩
theorem Did.acceptedAt (d : Did D C k s x s') {su j y} (e : s'.past.accepted su j = some y) : s.past.accepted su j = some y ∨
    ∃ p n r list K kind I, (s.place p).runs n = some r ∧ r.step = 4 ∧ r.invite = .setup K kind I ∧ r.me.index = j ∧ su = D.H (.su r.rid list) ∧
      (s'.place p).runs n = none := by
  cases d <;> first | exact .inl e | skip
  case accept p n list r K kind I su' live step invite _ _ name =>
    by_cases a : su = su' ∧ j = r.me.index
    · exact .inr ⟨p, n, r, list, K, kind, I, live.run, step, invite, a.2.symm, a.1.trans name, by simp⟩
    · refine .inl ?_
      simp only [update_apply] at e; split at e
      · subst su; rwa [update_of_ne fun h => a ⟨rfl, h⟩] at e
      · exact e
theorem Did.answers (hH : Injective D.H) (d : Did D C k s x s') {key y o a} (e : (key, D.H (.answer y o a)) ∈ s'.logs.tags) :
    (key, D.H (.answer y o a)) ∈ s.logs.tags ∨ ∃ q j G, x = .answer q y ∧ s.Member D q y.K j G ∧ key = y.ct.open q ∧
      a.claims = (s.place q).rows.map (fun z => (y.K, z.1, G.key)) ∧ s'.logs.tags = s.logs.tags ++ [(key, D.H (.answer y o a))] := by
  cases d <;> first | exact .inl e | refine (List.mem_append.1 e).imp_right fun e => ?_
  case answer q y' j G ct a' member _ claims _ _ _ =>
    simp only [List.map, List.mem_singleton, Prod.mk.injEq, hH.eq_iff, Word.answer.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact ⟨q, j, G, rfl, member, rfl, claims, rfl⟩
  all_goals
    obtain ⟨z, hz, e⟩ := List.mem_map.1 e
    obtain ⟨_, _, _, _, -, -, -, rfl⟩ := mem_tags.1 hz
    simp [hH.eq_iff] at e
theorem Did.signs (hH : Injective D.H) (d : Did D C k s x s') {K l tag body} (e : (q, D.H (.claim K l tag body)) ∈ s'.logs.sigs) :
    (q, D.H (.claim K l tag body)) ∈ s.logs.sigs ∨ (s.place q).seat = some (K, l) ∨
      ∃ n r kind I, (s.place q).runs n = some r ∧ r.invite = .setup K kind I ∧ r.me.index = l := by
  cases d <;> first | exact .inl e | refine (List.mem_append.1 e).imp_right fun e => ?_
  case accept p n list r K kind I su' live step invite _ _ name _ =>
    simp only [List.map, List.mem_singleton, Prod.mk.injEq, hH.eq_iff, Word.claim.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    exact .inr ⟨n, r, kind, I, live.run, invite, rfl⟩
  case invite => simp [hH.eq_iff] at e
  case hear => simp [hH.eq_iff] at e
  all_goals
    simp only [List.map, List.mem_singleton, Prod.mk.injEq, hH.eq_iff, Word.claim.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    first | exact .inl (State.Sits.seat ‹_›) | exact .inl (State.Member.toSits ‹_›).seat

end KeyMoves
