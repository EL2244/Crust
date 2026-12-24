import KeyMoves.Bytes.Proof.RepairGiven

/-! # Bytes and symbols: the answer to a request -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u v : Store F} {b : Book F} {s s' : State (On T)}
  {tr : List (State (On T))} {k : ℕ → T.V} {p d j : ℕ} {q q' : Request (On T)} {K : Com (On T)}
open Case

theorem keep_local {x x'} (h : X.Local b p x x') {l : List ℕ} (c : ∀ j ∈ l, b.Has (.cap (x'.toward p (X.G.com K) j).secret)) :
    X.Local b p (x.keep (l.map (K, ·))) (x'.keep (l.map (X.G.com K, ·))) :=
  { h with
    count := congrArg (· + 1) h.count
    kept := fun K₁ j => by simp only [Local.keep, h.kept, h.count, List.mem_map, Prod.mk.injEq, X.G.com_inj.eq_iff]
    caps := fun K₁ j m e => by
      simp only [Local.keep] at e
      split at e
      · next a => obtain ⟨_, a, a'⟩ := List.mem_map.1 a; cases a'; cases e; exact c _ a
      · exact h.caps _ _ _ e }
theorem step_answer' (p q) : X.StepOk C i (.answer p q) := fun k u₀ s s' tr b₀ ev st => by
  have hq₀ : X.Stays u₀.book (·.request X.G q) (b₀.request X.G q) := Kept.request st.kept
  simp only [Book.act]
  generalize b₀.request X.G q = q' at hq₀
  have wire : q.ct = ⟨0, .own (bits q.ct.secret)⟩ := by obtain ⟨a, c⟩ := st.wire; rw [← a, ← c]
  have hc₀ : X.Stays u₀.book (·.ct X.G ⟨0, .own (bits q.ct.secret)⟩) q'.ct := wire ▸ (request_parts hq₀ st.base.fine).2.2.1
  refine ⟨some [], fun _ => False, fun _ => True, fun _ y _ => y = .answer p q' ∧ ((val 0 (s'.veil.member X.G.D p)).isSome →
    (q'.ct.secret, bits (X.tagKey (q'.ct.open p))) ∈ X.guess), Sim.pure .nil, by simp, fun _ _ _ _ _ _ _ => .pure fun _ _ => rfl, nofun,
    fun _ _ w g => ⟨.refl w g, trivial⟩, fun b e v hv le f _ seen => ?_, by rintro _ _ _ ⟨rfl, -⟩; exact ⟨rfl, rfl⟩, ?_⟩
  · simp only [Tr.mend, hv]
    rcases m : val 0 (s'.veil.member X.G.D p) with _ | y
    · exact .pure fun _ _ => ⟨⟨rfl, nofun⟩, nofun⟩
    · refine (says_macKey f le st.base.fine hc₀ (by simpa using (Can.of_val m).member.named) seen).bind fun _ _ _ a => ?_
      subst a
      exact (Says.note f).bind fun _ _ _ a => .pure fun _ _ => ⟨⟨rfl, fun _ => a.2.guess (List.mem_singleton_self _)⟩, nofun⟩
  rintro u _ e h le m - ⟨rfl, guess⟩ - -
  have hq := hq₀.up le; have hc := hc₀.up le
  obtain ⟨eK, ea, -, names⟩ := request_parts hq h.fine
  refine ⟨fun _ => X.Sends s' p q', ?_⟩
  simp only [KeyMoves.step, KeyMoves.answer, val_bind, val_guard, ite_bind_in, Option.getD_some, List.not_mem_nil, false_implies, implies_true, true_and]
  refine Done.bind (member_sim h.rel) fun u₁ ⟨K, j, G⟩ ⟨K', j', G'⟩ mem n₁ ⟨e₁, e₂, sits, _, _, g⟩ => ?_
  dsimp only at e₁ e₂ sits g ⊢; subst e₁ e₂
  refine Done.bind (Sim.guard (by rw [eK, X.G.com_inj.eq_iff])) fun u₂ _ _ _ n₂ ⟨e₁, _⟩ => ?_
  subst e₁
  replace guess := guess (by rw [veil_member_val _ _ _ X.t, mem]; rfl)
  have key : G'.key = G.key := by rw [← g _ le_rfl h.fine]; rfl
  have loc := h.rel.place p
  have n := n₁.trans n₂
  have claims {c} (l : u.book ≤ c) (f : X.Fine c) : ((s.place p).rows.map fun y => (q.K, y.1, G.key)).map (fun y => (X.G.com y.1, c.name X.G y.2.1, y.2.2)) =
      (s'.place p).rows.map fun y => (q'.K, y.1, G'.key) := by
    have := congrArg (List.map fun n => (q'.K, n, G'.key)) (rows_same (loc.up f l) f fun _ _ => ()).1
    simpa only [List.map_map, Function.comp_def, eK, key] using this
  rw [← eK, ← ite_bind_in]
  have iff : q'.Sends q'.K j' ↔ q.asker ≠ j' ∧ (q.K.line q.asker).isSome := by simp [Request.Sends, eK, ea]
  have capped : Tr.Capped (F := F) s'.veil (.answer p q') ↔ q'.Sends q'.K j' ∧ F.cap ≤ ((s.place p).kept q.K q.asker).getD (s.place p).count := by
    simp [Tr.Capped, sits.seat', Request.Sends, and_assoc, eK, ea, loc.kept, loc.count]
  by_cases sends : q'.Sends q'.K j'
  swap
  · rw [if_neg (mt iff.2 sends), if_pos (mt capped.1 fun c => sends c.1)]
    simp only [if_neg sends, List.filterMap_nil, List.mapM_nil, val_pure, Option.bind_some]
    refine .of (Ends.given (wire ▸ decaps_gives sits.lt (hc.up n.le) (ct_ok h hc)) fun u₃ n₃ _ => ?_)
    replace n := n.trans n₃
    refine Ends.given (mac_gives (w' := .answer q' none ⟨(s'.place p).rows.map fun y => (q'.K, y.1, G'.key), none, []⟩) (fun c l f => by
      simp only [Book.word, Book.answer, hq c (n.le.trans l) f, claims (n.le.trans l) f, Option.map_none, List.map_nil])
      (under_answer n.fine (hc.up n.le) sits.lt guess _ _)) fun v n₄ mac => .pure ?_
    replace n := n.trans n₄
    have no (σ) : ¬ X.Sends s' p q' σ := fun ⟨⟨j, a, c⟩, _⟩ => by cases (eK ▸ a).symm.trans sits.seat'; exact sends c
    refine ⟨rfl, ((h.rel.up n.fine n.le).put (keep_local (K := q.K) (l := []) (loc.up n.fine n.le) nofun)).logs _, fun z a => n.le.2 ((h.sealed z).2 a),
      fun σ c => (no σ c).elim, .inl fun _ => no _, by simp, by simpa [Case.signs] using n.signed, _, by simp [Case.signs, Tr.join]; rfl, fun e seen => ?_⟩
    refine (answer_form (L := []) (ct := q'.ct) (c := fun _ => 0) (t := none) (o := none) (cl := (s'.place p).rows.map fun y => (q'.K, y.1, G'.key))
      (old := s'.logs.tags) (key := q'.ct.open p) n.fine n.le h.fine hc sits.lt seen rfl (fun _ _ a => (n.new _ a).resolve_right fun c => c.2.1 trivial)
      nofun nofun rfl mac.1 ?_).mono fun _ _ _ a => ⟨a.1, fun σ c => (no σ c).elim⟩
    unfold tagKey; split
    exacts [.inr (.inl (by simp)), .inl rfl]
  rw [if_pos (iff.1 sends)]
  by_cases cap : F.cap ≤ ((s.place p).kept q.K q.asker).getD (s.place p).count
  · rw [if_neg (not_not.2 (capped.2 ⟨sends, cap⟩))]
    exact Done.bind (o := (none : Option Unit)) (g := fun _ => none) (R := fun _ _ _ => False) (encaps_capped cap) fun _ _ _ c => nomatch c
  rw [if_pos (mt capped.1 fun c => cap c.2)]
  obtain ⟨ct, hct⟩ : ∃ ct, ct = (s'.place p).toward p q'.K q'.asker := ⟨_, rfl⟩
  have sec : ct.secret = .kept p (X.G.com q.K) q.asker (((s.place p).kept q.K q.asker).getD (s.place p).count) := by rw [hct, Local.toward, eK, ea, loc.kept, loc.count]
  simp only [if_pos sends, ← hct]
  rw [val_mapM X.t _ _ (fun y : Given T => (y.1, y.2.1 q'.asker + (X.t (some ct.secret, X.G.H (.cellPad q' p y.1 ct))).1, saltWrap X.G.D p q' ct y.1 y.2.2.rid))
    fun _ _ => rfl]
  simp only [Option.bind_some, val_pure]
  have seated : ∃ j, (s'.place p).seat = some (q'.K, j) ∧ q'.Sends q'.K j := ⟨j', eK ▸ sits.seat', sends⟩
  have ok : q'.K.Ok X.G.D := eK ▸ (h.trace.seat_ok List.mem_cons_self sits.seat').2.2.2.1
  have toward : u.mode.toward = towardOf X.G s p q.K := by rw [m]; rfl
  refine .sure ?_
  replace n : X.Next (fun σ => X.Calm s' tr σ ∨ X.Sends s' p q' σ) u u₂ := { n with toGrows := n.toGrows.mono fun _ => .inl }
  refine Ends.given (encaps_gives sits.lt (not_le.1 cap) (aimed_of h sits toward n.toGrows n.wf n.fine (.inl rfl) (X.G.com_ok.1 (eK ▸ ok)) rfl
    ⟨.inr ⟨seated, .inl (by rw [← hct, sec])⟩, .inr ⟨seated, .inr (.inl (by rw [← hct, sec]))⟩⟩)) fun u₃ n₃ has => ?_
  replace n := n.trans n₃
  rw [← sec] at has ⊢
  refine Ends.given (cells_gives h hq m sits sends n hct has) fun u₄ n₄ sent => ?_
  replace n := n.trans n₄
  refine Ends.given (wire ▸ decaps_gives sits.lt (hc.up n.le) (ct_ok h hc)) fun u₅ n₅ _ => ?_
  replace n := n.trans n₅
  obtain ⟨x, line⟩ := Option.isSome_iff_exists.1 (iff.1 sends).2
  have tg : ct.target = X.G.ekIn q.K x.1 := by rw [hct, Local.toward, eK, ea, X.G.com_line, line]; rfl
  have hid {y : Given T} {r} (o : X.G.host q'.K q'.asker = some r) : ¬ u.book.Has (.pad (saltWrap X.G.D p q' ct y.1 y.2.2.rid).stream 0) :=
    fun a => pad_hidden h.trace sits.lt o (hct ▸ h.sound _ a)
  refine Ends.given (mac_gives (w' := .answer q' ((some ct.target).map fun e => X.G.ekOf (X.G.ekBack e)) ⟨(s'.place p).rows.map fun y => (q'.K, y.1, G'.key), some ct,
    (given (s'.place p) q').map (X.worded u.book p q' ct fun y => y.2.1 q'.asker + (X.t (some ct.secret, X.G.H (.cellPad q' p y.1 ct))).1)⟩) (fun c l f => ?_)
    (under_answer n.fine (hc.up n.le) sits.lt guess _ _)) fun v n₆ mac => .pure ?_
  · have l₃ : u₃.book ≤ c := n₄.le.trans (n₅.le.trans l)
    have e₁ : c.ct X.G ⟨0, .own (X.str (.cap ct.secret))⟩ = ct := by
      have := stays_ct (sec ▸ has) n₃.wf.fit c l₃ f
      rw [← sec, X.G.com_line, line] at this; exact this.trans (by rw [show ct = ⟨ct.target, ct.secret⟩ from rfl, tg]; rfl)
    simp only [Book.word, Book.answer, hq c (n.le.trans l) f, claims (n.le.trans l) f, line, Option.map_some, tg, Scene.back_ekIn, e₁, List.map_map]
    congr 2
    refine List.map_congr_left fun y my => ?_
    obtain ⟨a, mem⟩ := mem_given my
    have nm : y.1 = X.G.H (.sheet y.2.2) := (h.trace.row_passed X.G.H_inj mem).1
    obtain ⟨z, rel⟩ := rel_right (given_rel loc names) my
    have dig : c.name X.G (X.dig y.1) = y.1 := by
      have := rel.1 c (n.le.trans l) f
      rw [nm] at this ⊢; rw [dig_H, ← (f.name_eq.1 this).2]; exact this
    simp only [Function.comp, worded, dig, Book.wrapTo, Tr.worded, ← eK, ← ea]
    split
    · next o =>
      obtain ⟨r, o⟩ := Option.isSome_iff_exists.1 o
      rw [saltSent, Case.sent, if_neg (hid o)]
      exact congrArg (fun w => (_, _, w)) (stays_wrap_one ((sent y my).2.resolve_left (hid o)) c (n₅.le.trans l) f)
    · rfl
  replace n := n.trans n₆
  have l₄ : u₄.book ≤ v.book := n₅.le.trans n₆.le
  have count : (((s'.place p).kept q'.K q'.asker).getD (s'.place p).count) < (s'.place p).count + 1 := by
    rcases e : (s'.place p).kept q'.K q'.asker with _ | m
    exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt (h.sound _ (loc.caps _ _ _ e) _ _ _ _ rfl).1]
  refine ⟨by simp [given, Function.comp_def], ?rel, fun z a => n.le.2 ((h.sealed z).2 a), ?sound,
    .inr (linked_after h sits toward n.toGrows n.wf n.fine ?seats ?counts ?caps), by simp, by simpa [Case.signs] using n.signed, _,
    by rw [show List.drop s'.logs.sigs.length _ = [] by simp]; exact (List.append_nil _).symm, fun e seen => ?form⟩
  case rel =>
    rw [eK, ea]
    exact ((h.rel.up n.fine n.le).put (keep_local (K := q.K) (l := [q.asker]) (loc.up n.fine n.le) (by
      simpa only [List.mem_singleton, forall_eq, ← eK, ← ea, ← hct] using has.up (n₄.le.trans l₄)))).logs _
  case sound =>
    rintro _ ⟨-, rfl | rfl | ⟨y, my, rfl⟩⟩
    iterate 2
      rintro _ _ _ _ ⟨⟩
      exact ⟨by simpa [Local.keep] using count, ok, by simp [Local.keep, sits.seat'], sends.2⟩
    exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map_of_mem my, rfl⟩), hct ▸ rfl, rfl⟩
  case seats => exact fun r => put_keep (·.seat) rfl
  case counts =>
    intro r; simp only [State.tag_place, State.wrap_place, State.put_place]; split
    · subst r; exact Nat.le_succ _
    · exact le_rfl
  case caps =>
    rintro _ _ _ _ (c | ⟨-, c | c | ⟨_, _, c⟩⟩)
    · exact (c.2.1 trivial).elim
    · cases c; simpa [Local.keep] using count
    · cases c
    · cases c
  case form =>
    refine (answer_form (L := given (s'.place p) q') (t := some ct.target) (o := some ct) (old := s'.logs.tags) (key := q'.ct.open p) n.fine n.le h.fine hc sits.lt seen rfl (fun _ _ a => (n.new _ a).resolve_right ?_) (fun y my => ⟨?_, fun z mz => ?_⟩)
      (by simpa using has.up (n₄.le.trans l₄)) rfl mac.1 ?_).mono fun _ _ _ a =>
      ⟨a.1.trans (by simp [List.flatMap_map, ← List.map_eq_flatMap, bits]), ?_⟩
    · rintro (c | ⟨-, c | c | ⟨_, _, c⟩⟩)
      exacts [c.2.1 trivial, (nomatch c), (nomatch c), (nomatch c)]
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map_of_mem my, rfl⟩)
    · cases List.mem_singleton.1 mz
      split
      · next c =>
        refine ⟨knows_mono (List.Subset.refl _) ((h.sound _ c).resolve_right ?_), _, key_of ((sent y my).1.up l₄) n.wf.fit⟩
        rintro (⟨_, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, le⟩) <;>
          simp only [saltWrap, Scene.D_H, KeyMoves.Key.prf.injEq, X.G.H_inj.eq_iff, KeyMoves.Word.saltPad.injEq, reduceCtorEq, and_false] at e
        exact absurd sits.lt (not_lt.2 (e.2.2.1 ▸ le))
      · next c => exact ((sent y my).2.resolve_left c).up l₄
    · unfold tagKey; split
      swap; · exact .inl rfl
      rcases o : X.G.host q'.K q'.asker with _ | r
      · exact .inr (.inr ⟨_, rfl, .inr ⟨_, _, _, rfl, sends.2, o⟩⟩)
      · obtain ⟨a, lt⟩ := X.G.host_iff.1 o
        have : ct.target = r := by rw [hct, Local.toward, a]; rfl
        refine .inr (.inl (List.mem_append_right _ (List.mem_singleton.2 ?_)))
        rw [Option.map_some, this, X.G.ekBack_lt lt, X.G.ekOf_ek lt]
        exact congrArg (fun l => (_, X.G.H (.answer _ _ ⟨_, _, l⟩))) (List.map_congr_left fun y _ => by simp [worded, Tr.worded, o])
    · rintro _ ⟨-, rfl | rfl | ⟨y, my, rfl⟩⟩ c pr
      exacts [hct ▸ a.2.1 ct rfl, pr.elim, hct ▸ a.2.2 y my (hct ▸ c)]

end KeyMoves.Bytes
