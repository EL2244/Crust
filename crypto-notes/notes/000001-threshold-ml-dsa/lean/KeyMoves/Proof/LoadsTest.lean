import KeyMoves.Proof.LoadsBlinds

/-! # The chance that the test of Verdict passes on a false reply -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st : State T} {tr : List (State T)} {p : ℕ}
  {name : T.Name} {sum own : T.B} {e : T.V} {l : Load T} {b : Stop T}

/-- The next act is the test of a reply, and the points of the source are true. -/
structure Tests (D : Design T) (b : Stop T) (p : Place) (name : T.Name) (sum : T.B) (l : Load T) (e : T.V) (own : T.B) : Prop where
  act : b.1 = some (.testVerdict p name sum)
  load : (b.2.1.1.place p).loads name = some l
  last : l.last = some (D.H (.chain name e), own)
  lies : ∃ F, Lies D b.2.1.2 (statesOf b) l.order F
def LuckyBlind (D : Design T) (b : Stop T) (t : Pos T → Val T) : Prop :=
  ∃ p name sum l e own, Tests D b p name sum l e own ∧ sum + own = 0 ∧ b.2.1.1.check D b.2.1.2 t (name, e) ≠ 0
def markOf (D : Design T) (b : Stop T) : Mark T := match b.1 with
  | some (.testVerdict p name _) =>
    ⟨b.2.1.1.blank, name, (((b.2.1.1.place p).seat).map (·.2)).getD 0, epsilon (Lies D b.2.1.2 (statesOf b) (D.orderOf name))⟩
  | _ => ⟨{}, D.H .none, 0, 0⟩
theorem lies_shift (ω) (o : Order T) : Lies D k (tr.map (·.shift { own := ω })) o = Lies D k tr o := by
  funext F
  refine propext (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h s hs p j G m g row e => ?_, fun h s hs p j G m g row e => ?_⟩)
  · refine (add_zero _).symm.trans (h _ (List.mem_map_of_mem hs) p j G ⟨⟨m.named, m.gone, m.seat⟩, m.gen⟩ g (row.shift { own := ω } p o.source) ?_)
    rw [State.shift_place, Local.shift_lookup, Option.mem_def.1 e]; rfl
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨row', a, b⟩ := shift_lookup _ _ _ e
    exact b.trans (h s hs' p j G ⟨⟨m.named, m.gone, m.seat⟩, m.gen⟩ g row' a)
theorem State.check_still (hH : Injective D.H) {t' m y} (h : ∀ z ∈ (blindMover hH C 0).still m, t z = t' z) : st.check D k t y = st.check D k t' y := by
  rw [State.check, State.check, h (weightsAt D y) (.inl ⟨_, rfl⟩), State.miss_congr fun _ _ _ _ => h _ (.inr ⟨_, _, _, rfl⟩)]
/-- After the move the course is the same, and the own term has moved by a multiple of the check. -/
theorem Tests.move (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T (Option (Act T))} (eb : tabVal t (course D C A) = some b)
    (u : Tests D b p name sum l e own) (a : T.B) : ∃ b' l', tabVal (t + (markOf D b).delta D C t a) (course D C A) = some b' ∧ markOf D b' = markOf D b ∧
      Tests D b' p name sum l' e (own + a * b.2.1.1.check D b.2.1.2 t (name, e)) ∧
      ∀ t' y, b'.2.1.1.check D b'.2.1.2 t' y = b.2.1.1.check D b.2.1.2 t' y := by
  obtain ⟨xs, -, a₁, -, a₃⟩ := course_val eb
  have h : TraceOn D C b.2.1.2 t (statesOf b) := by rw [a₁, a₃]; exact states_on ..
  obtain ⟨s₀, h₀, v, G, -, -, -, m, -⟩ := h.load_from (.head _) u.load
  have seat := (h.trace.before h₀).seat _ _ m.seat
  have ord : D.orderOf name = l.order := by rw [(h.trace.load_born hD.names (.head _) _ u.load).1, D.orderOf_H hD.names]
  have mk : markOf D b = ⟨b.2.1.1.blank, name, v, epsilon (Lies D b.2.1.2 (statesOf b) l.order)⟩ := by simp only [markOf, u.act, seat, ord]; rfl
  obtain ⟨b', e', u₁, u₂, u₃, -⟩ := course_shift (δ := (markOf D b).delta D C t a) rfl eb fun y _ tr pre etr H => by
    rw [mk]; exact compat_blind hD hC H u.load u.last seat (by rw [← etr]; exact epsilon_spec u.lies)
  obtain ⟨x', ⟨s', k'⟩, hist⟩ := b'
  cases u₁; cases u₂
  refine ⟨_, _, e', ?_, ⟨u.act, congrArg (Option.map _) u.load, ?_, ?_⟩, fun _ _ => rfl⟩
  · simp only [markOf, u₃, lies_shift]; rfl
  · simp only [u.last, Option.map_some, and_self, if_true]
  · rw [u₃, lies_shift]; exact u.lies

theorem blinds_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T (Option (Act T))} {I} (hI : Covers I (course D C A)) :
    eager I (course D C A) (LuckyBlind D) ≤ e₃ := by
  have hH := hD.names
  refine orbit_le hI (blindMover hH C) (blindMover hH C 0).still (fun _ => rfl) (fun a a' m t => ?_) (markOf D)
    (fun b _ => ∃ p name sum l e own, Tests D b p name sum l e own) _ (fun _ _ _ _ h => h) (fun b t t' _ h => ?_)
    (fun _ _ ⟨p, n, s, l, e, o, u, _⟩ => ⟨p, n, s, l, e, o, u⟩) (fun t b a eb => ?_) (hD.rings (D.home 0).1.profile).errors.2.2
    fun t b eb => ?_
  · funext ⟨o, n⟩
    cases o <;> simp only [blindMover, Mark.delta, Pi.add_apply, add_zero]
    split <;> simp [ofCheck, add_mul]
  · exact fun ⟨p, n, s, l, e, o, u, v, w⟩ => ⟨p, n, s, l, e, o, u, v, State.check_still hH h ▸ w⟩
  · rintro ⟨p, n, s, l, e, o, u⟩
    obtain ⟨b', l', e', m, u', -⟩ := u.move hD hC eb a
    exact ⟨b', e', ⟨_, _, _, _, _, _, u'⟩, m⟩
  · rintro ⟨p, n, s, l, e, o, u⟩
    have key (a) : (∃ b', tabVal (t + (blindMover hH C a).by_ (markOf D b) t) (course D C A) = some b' ∧
        LuckyBlind D b' (t + (blindMover hH C a).by_ (markOf D b) t)) →
        b.2.1.1.check D b.2.1.2 t (n, e) ≠ 0 ∧ a * b.2.1.1.check D b.2.1.2 t (n, e) = - (s + o) := by
      rintro ⟨b', e', p', n', s', l', y', o', u', v, w⟩
      obtain ⟨b'', l'', e'', -, u'', c⟩ := u.move hD hC eb a
      cases e'.symm.trans e''
      cases u'.act.symm.trans u''.act
      cases u'.load.symm.trans u''.load
      obtain ⟨g, rfl⟩ := Prod.mk.inj (Option.some.inj (u'.last.symm.trans u''.last))
      cases (Word.chain.inj (hH g)).2
      rw [c, ← State.check_still (C := C) (m := markOf D b) hH fun z hz => by rw [Pi.add_apply, (blindMover hH C a).zero _ _ z hz, add_zero]] at w
      exact ⟨w, by linear_combination v⟩
    by_cases z : b.2.1.1.check D b.2.1.2 t (n, e) = 0
    · exact (share_false fun a h => (key a h).1 z).le.trans (hD.rings (D.home 0).1.profile).errors.2.2
    · exact (share_mono fun a h => (key a h).2).trans ((hD.rings (D.home 0).1.profile).blind _ z _)

end KeyMoves
