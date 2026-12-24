import KeyMoves.Proof.OpenTrack

/-! # Each act that is taken changes the veiled state as tracked -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {x : Act T} {p n : ℕ}

theorem update_opt {X Y Z : Type} [DecidableEq X] (f : X → Option Y) (g : Y → Z) (a : X) (v : Option Y) :
    (fun n => (update f a v n).map g) = update (fun n => (f n).map g) a (v.map g) := update_map f (fun _ => g) a v
theorem mute_place (p : ℕ) : st.mute.place p = (st.place p).veil := rfl
theorem mute_put (x : Local T) : (st.put p x).mute = st.mute.put p x.veil := by
  simp only [State.put, State.mute, State.veil]; congr 1; funext q; by_cases e : q = p
  · subst e; simp
  · simp [e]
theorem mute_putRun (r : Option (Run T)) : (st.putRun p n r).mute = st.mute.putRun p n (r.map Run.veil) := by
  simp only [State.putRun, mute_put, mute_place, Local.veil, update_opt]
theorem mute_sign (ws) : (st.sign D p ws).mute = st.mute := rfl
theorem mute_tag (ws) : (st.tag D ws).mute = st.mute := rfl
theorem mute_wrap (ws) : (st.wrap ws).mute = st.mute := rfl
theorem mute_show (ws) : (st.show ws).mute = st.mute := rfl
theorem mute_past {s s' : State T} {h : History T} (e : s.mute = s') : ({ s with past := h } : State T).mute = { s' with past := h } := e ▸ rfl
theorem mute_onRun {r} (h : (st.place p).runs n = some r) (f) : st.mute.onRun p n f = f r.veil := by
  simp only [State.onRun, mute_place, Local.veil, h]; rfl
theorem mute_onSeat {K j} (h : (st.place p).seat = some (K, j)) (f) : st.mute.onSeat p f = f K j := by
  simp only [State.onSeat, mute_place, Local.veil, h]; rfl
theorem mute_next {r r'} (live : st.Live D p n r) (next : r.Next D st p n x r') :
    (st.putRun p n (some r')).mute = st.mute.onRun p n fun r => st.mute.putRun p n (some (r.track D p x)) := by
  rw [mute_onRun live.run, mute_putRun, Option.map_some, next.veil]
theorem mute_withRow (y : Local T) (K j row s) : (st.withRow D p y K j row s).mute = st.mute.noRow D p y.veil K j s := by
  refine mute_past ?_
  rw [mute_put]; simp only [Local.veil, List.map_append]; rfl

theorem Did.mute (h : Did D C k st x st') (hx : ∀ p n a, x ≠ .file p n a) : st'.mute = track D x st.mute := by
  cases h
  case file => exact (hx _ _ _ rfl).elim
  case hear live next | takeTask live next | roots live next | deal live next | openCoin live next | combine live next | commit live next
    | echoShare live next | passOffset live next => exact mute_next live next
  case send live next _ _ | openShare live next _ => exact mute_next live next
  case enter | drawSalt | see | restart => exact mute_put _
  case confirm => exact mute_putRun (st := st) none
  case holdPadded name _ => subst name; exact mute_put _
  case testPass | testFail | sendTerm => rw [track]; refine (mute_put (st := st) _).trans ?_; simp only [Local.veil, update_opt]; rfl
  case dropSetup => rw [track, mute_put]; simp only [mute_place, Local.veil, filter_map_opt]; rfl
  case lose => rw [track]; refine mute_past ?_; rw [mute_put]; simp only [mute_place, Local.veil, update_opt, List.filter_map]; rfl
  case ask member _ _ request => subst request; rw [track, mute_onSeat member.seat]; exact mute_put _
  case answer member _ _ _ _ => rw [track, mute_onSeat member.seat]; exact mute_put (st := st) _
  case erase member _ _ _ _ => rw [track, mute_onSeat member.seat]; exact mute_past (mute_put _)
  case holdBare member _ _ _ name _ => subst name; rw [track, mute_onSeat member.seat, show (st.mute.place _).gen = _ from member.gen]; exact mute_put _
  case keepFirst birth _ _ _ =>
    rw [track, show st.mute.births _ = _ from birth, mute_put]; simp only [Local.veil, update_opt]; rfl
  case genesisFirst gens _ _ _ seat first =>
    rw [track, show st.mute.gens _ = _ from gens, Option.elim, if_pos (by simp [mute_place, Local.veil, first]), mute_onSeat seat]
    exact mute_past (mute_put _)
  case genesisLater gens _ _ _ _ _ first =>
    rw [track, show st.mute.gens _ = _ from gens, Option.elim, if_neg (by simp [mute_place, Local.veil, first])]
    exact mute_put _
  case invite sits _ _ _ _ _ run =>
    subst run; rw [track, mute_onSeat sits.seat, mute_sign, mute_put]; simp only [Local.veil, update_opt]; rfl
  case openCoins live next out =>
    rw [track, mute_onRun live.run, show (Run.veil _).out _ = _ from out, mute_show, mute_put, ← next.veil]; simp only [Local.veil, update_opt]; rfl
  case disclose run _ _ => rw [track, mute_onRun run]; exact mute_past (mute_putRun (st := st) none)
  case complain live _ _ _ _ => rw [track, mute_onRun live.run]; exact mute_past (mute_putRun (st := st) none)
  case accept live _ invite _ _ name =>
    obtain ⟨rfl, rfl⟩ := Run.setup_sides invite
    subst name; rw [track, mute_onRun live.run]; refine mute_past ?_
    rw [mute_sign, mute_put]; simp only [Local.veil, update_opt]; rfl
  case admit sits name setup _ =>
    subst name; rw [track, mute_onSeat sits.seat]; dsimp only; rw [show (st.mute.place _).setups _ = _ from setup]; exact mute_past (mute_put _)
  case bindNew live next rows me =>
    obtain ⟨-, rfl⟩ := rows.sides
    rw [track, mute_onRun live.run, if_pos (show (Run.veil _).me.new = true from me), ← next.veil, ← Option.map_some, ← mute_putRun]
    simp only [State.mute, State.veil, List.map_append, Run.binds, Run.salts, List.map_map]; rfl
  case bindOld live next me =>
    rw [track, mute_onRun live.run, if_neg (by simp [Run.veil, me]), ← next.veil, ← Option.map_some, ← mute_putRun, List.append_nil]; rfl
  case store live _ rows gen _ _ _ _ sheet _ =>
    obtain ⟨rfl, rfl⟩ := rows.sides
    subst sheet; rw [track, mute_onRun live.run, show (st.mute.place _).gen = _ from gen, mute_withRow]; simp only [Local.veil, update_opt]; rfl
  case mend member _ _ _ _ _ _ => rw [track, mute_onSeat member.seat, mute_withRow]; rfl
  case sendVerdict load _ _ =>
    rw [track, mute_put]; simp only [mute_place, Local.veil, update_opt, load]; rfl
  all_goals rfl
theorem file_mute {a o} (h : Can (file D st p n a) (o, st')) : st'.mute = track D (.file p n a) st.mute := by
  obtain ⟨⟨K, u, G⟩, m, h⟩ := h.bind
  obtain ⟨⟨q, j⟩, b, h⟩ := h.some
  obtain ⟨-, h⟩ := h.guard
  obtain ⟨cells, c, e⟩ : ∃ cells : List (T.Name × Cell T × Option (Key T)), (cells.map fun y => (y.1, 0, y.2.2)) = filedKeys D p K q a ∧
      st' = st.put p { st.place p with
        asked := update (st.place p).asked n none, claims := (st.place p).claims ++ a.claims.map fun y => (y.1, j, y.2)
        cells := fun name => update ((st.place p).cells name) j ((cells.lookup name).or ((st.place p).cells name j)) } := by
    unfold filedKeys
    dsimp only at h
    split at h <;> rename_i e <;> obtain ⟨cells, c, h⟩ := h.bind <;> simp only [e]
    · refine ⟨cells, ?_, h.last⟩
      replace c := can_mapM c
      clear * - c
      generalize (if q.K = K then _ else _ : List _) = l at c
      induction c with
      | nil => rfl
      | cons a _ ih => obtain ⟨_, -, a⟩ := a.bind; cases a.done; exact congrArg _ ih
    · cases c.done; exact ⟨[], rfl, h.last⟩
  rw [e, track, mute_onSeat m.member.seat, show (st.mute.place _).asked _ = _ from b, mute_put, Option.elim, ← c]
  simp only [mute_place, Local.veil, lookup_map_snd cells fun _ y => ((0 : Cell T), y.2)]
  congr 2; funext name; rw [update_opt, Option.map_or]
theorem Can.mute {o} (h : Can (step D C k x st) (o, st')) : st'.mute = track D x st.mute := by
  by_cases hx : ∀ p n a, x ≠ .file p n a
  · exact h.did.mute hx
  · push Not at hx; obtain ⟨p, n, a, rfl⟩ := hx; exact file_mute h

end KeyMoves
