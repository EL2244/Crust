import KeyMoves.Bytes.Proof.SetupRootsStep

/-! # Bytes and symbols: Roots -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool}

theorem roots_ok (p n part) : X.StepOk C i (.roots p n part) := by
  intro k u s s' tr b₀ ev st y
  have f : X.Fine u.book := ⟨st.base.good, st.base.wf.fit⟩
  have hw (g) (m : g ∈ lines) : X.Stays u.book (·.wrap X.G (part g)) (b₀.wrap X.G (part g)) :=
    (st.kept.mono fun _ h => List.mem_flatMap.2 ⟨g, m, h⟩).wrap
  have runs := (st.base.rel.place p).runs n
  let P (σ : Term T) := ∃ r' ∈ (s'.place p).runs n, ∃ g ∈ unowned X.G r', ∃ z ∈ (part g).keys.zipIdx, σ = .pad (r'.stream X.G.D g g r'.me.index) z.2
  have idle {r' g} (e : (s'.place p).runs n = some r') (m : g ∈ unowned X.G r') : 2 ≤ r'.step ∧ X.Idle (r'.stream X.G.D g g r'.me.index) := by
    obtain ⟨a, c⟩ := of_decide_eq_true (List.mem_filter.1 m).2
    obtain ⟨K, kind, I, hI, d⟩ := givers_setup a
    have h2 := two_le (st.base.trace.fine (.head e)) d
    exact ⟨h2, stream_idle st.base.trace e hI h2 (by rwa [hI] at c)⟩
  have tied : List.Forall₂ (X.Tied u.book) (heeds F.design s (.roots p n part)) (heeds X.G.D s'.veil y) ∧ (heeds X.G.D s'.veil y).length ≤ 256 := by
    simp only [y, Book.act, heeds, veil_runs]
    rcases e' : (s'.place p).runs n with _ | r' <;> rcases e : (s.place p).runs n with _ | r <;> rw [e, e'] at runs <;> cases runs
    · exact ⟨.nil, Nat.zero_le _⟩
    rename_i rel
    have fl := rel.fields f
    have fine := st.base.trace.fine (.head e')
    simp only [Option.map_some, Option.elim_some, heed_veil, givers_veil, ← givers_eq fl f]
    refine ⟨?_, (List.length_filterMap_le ..).trans ?_⟩
    · rcases eq_or_ne (givers X.G.D r') [] with c | c
      · rw [c]; exact .nil
      obtain ⟨g, m⟩ := List.exists_mem_of_ne_nil _ c
      obtain ⟨K, kind, I, hI, d⟩ := givers_setup m
      have h2 := two_le fine d
      have takes : X.G.Takes r'.th r.me := (takes_iff fine h2 hI).2 (by have := fine_host fine; rw [hI, fl.me] at this; simp [Invite.side] at this; simp [this])
      refine heed_tied rel fine (fl.step ▸ h2) f ?_
      rw [Entries, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun g m => ⟨rfl, fun c l fc => by
        simp only [Book.entry, Book.wrapTo, if_pos takes, hw g ((cast_length fine).2.2.2.1 g (let ⟨_, _, _, _, d⟩ := givers_setup m; d)) c l fc]⟩
    · refine le_trans ?_ (cast_length fine).1
      simp only [List.length_map, givers, roles, List.length_append]
      split
      · exact (List.length_filter_le ..).trans (Nat.le_add_right ..)
      · exact Nat.zero_le _
  refine ⟨some (heeds X.G.D s'.veil y), P, fun b => ∀ σ, P σ → b.Has σ, fun b y' e => ∃ part', y' = .roots p n part' ∧ ∀ r' ∈ (s'.place p).runs n, ∀ g,
      if g ∈ unowned X.G r' then Opened X b (r'.stream X.G.D g g r'.me.index) (part g) (part' g) e.book else part' g = b₀.wrap X.G (part g),
    Sim.pure tied.1, tied.2.trans (Nat.le_add_right ..), fun b e v hv _ _ _ => .pure fun _ _ => by rw [hv]; rfl, ?_, fun u₁ n₁ => ?_, fun b e v hv le fb A _ => ?_, ?_, ?_⟩
  · rintro _ ⟨r', e, g, m, z, -, rfl⟩; exact ⟨.inr (idle e m).2, nofun⟩
  · refine tries_of (o := ((s'.place p).runs n).bind fun _ => some ()) (Sim.bind (.need runs) fun v r r' e nv rel => ?_) fun e _ _ ⟨r', a, _⟩ => by simp [Option.mem_def.1 a] at e
    have fl := rel.fields f
    have fine := st.base.trace.fine (.head e)
    rw [show (lines.filter fun g => g ∈ givers F.design r ∧ owner X.G.P F (r.invite.side false) g = none) = unowned X.G r' by
      simp only [unowned, givers_eq fl f, fl.side, X.G.host_none], ← fl.me]
    refine (Gives.forM (Q := fun g b => ∀ z ∈ (part g).keys.zipIdx, b.Has (.pad (r'.stream X.G.D g g r'.me.index) z.2)) (fun _ _ _ l q z m => (q z m).up l)
      fun v₁ m₁ g m => ?_).simTo ?_
    · have l₁ := (n₁.le.trans nv.le).trans m₁.le
      refine (stream_gives (rel.up l₁) fine (fl.step ▸ (idle e m).1) st.base.zero).bind fun v₂ m₂ a₂ => Gives.bind
        (Gives.mapM (j := fun z => xor z.1 (.own (X.str (.pad (r'.stream X.G.D g g r'.me.index) z.2)))) (fun _ => .has _) fun v₃ m₃ z hz => ?_) fun _ _ q => .pure q
      have gr := ((nv.trans m₁).trans m₂).trans m₃
      refine (pad_new ((key_of a₂ m₂.wf.fit).up m₃.le) (by rw [gr.mode, n₁.mode, st.mode]) (fun x c => ?_) (.inr ⟨r', e, g, m, z, hz, rfl⟩)).map _
      rcases gr.new _ c with c | c | ⟨_, _, _, _, _, _, c⟩
      · obtain ⟨w, a, d, -⟩ := st.base.sound _ ((n₁.new _ c).resolve_right fun c => c.2.1 trivial)
        exact idle_unsent st.base.trace (idle e m).2 w a d
      exacts [c.2.1 trivial, nomatch c]
    · rintro _ _ q _ ⟨r'', a, g, m, z, hz, rfl⟩
      cases e.symm.trans a; exact q g m z hz
  · simp only [y, Book.act, Tr.mend, hv, veil_runs]
    rcases e' : (s'.place p).runs n with _ | r'
    · exact .pure fun _ _ => ⟨⟨_, rfl, nofun⟩, fun _ ⟨_, a, _⟩ => by simp [e'] at a⟩
    refine (says_mapR (l := unowned X.G r') (R := fun g (z : ℕ × Wrap (On T)) c => z.1 = g ∧ Opened X b (r'.stream X.G.D g g r'.me.index) (part g) z.2 c)
      (fun _ _ _ _ l q => ⟨q.1, q.2.1, q.2.2.1.imp fun _ _ a => ⟨a.1, fun m => (a.2 m).up l⟩, fun z m => (q.2.2.2 z m).up l⟩) fun e₁ _ g m =>
        (Says.uncover fb fun z hz => A _ ⟨r', e', g, m, z, hz, rfl⟩).map (j := (g, ·)) fun _ _ _ q => ⟨rfl, q⟩).bind fun l e₁ _ q => .pure fun e₂ l₂ => ?_
    have all (g) := lookup_rel' (g := g) (R := fun g a => Opened X b (r'.stream X.G.D g g r'.me.index) (part g) a e₂.book) (q.imp fun _ _ a => (⟨a.1, a.2.1, a.2.2.1.imp fun _ _ a => ⟨a.1, fun m => (a.2 m).up l₂⟩, fun z m => (a.2.2.2 z m).up l₂⟩ :
      _ ∧ Opened X b _ _ _ e₂.book)) (b₀.wrap X.G (part g))
    refine ⟨⟨_, rfl, fun _ a g => Option.some.inj a ▸ all g⟩, ?_⟩
    rintro _ ⟨r'', a, g, m, z, hz, rfl⟩ - -
    cases e'.symm.trans a
    exact ((if_pos m).mp (all g)).2.2 z hz
  · rintro b _ e ⟨_, rfl, -⟩; exact ⟨rfl, rfl⟩
  · rintro u₁ _ e b le - - ⟨part', rfl, h⟩ pub
    exact roots_step b pub (fun g m => (hw g m).up le) h

end KeyMoves.Bytes.Setups
