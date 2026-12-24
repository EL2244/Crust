import KeyMoves.Proof.BlameRules

/-! # The commit point and the long opening -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem guard_pass {P : Prop} [Decidable P] (h : P) : (guard P : Code T Unit) = pure () := if_pos h
/-- A step whose code is a value. -/
theorem passes {c : Step T} {ok x o s₁ r'} {Q : List (Val T) → Run T → Prop} {G : State T → Prop} (code : c = pure (o, s₁)) (next : r.Next D s p n x r')
    (run : (s₁.place p).runs n = some r') (a : Q o r') (g : G s₁) :
    Sure c ∧ ∀ o s', Leads ok c.run (some (o, s')) → ∃ r', (s'.place p).runs n = some r' ∧ r.Next D s p n x r' ∧ Q o r' ∧ G s' := by
  subst code; exact ⟨.pure _, fun _ _ e => by cases e; exact ⟨r', run, next, a, g⟩⟩
/-- The tags that a role sends to the other old roles stand in the log. -/
theorem Move.Base.sends {w : Stage T X} (h : z.Base D C A S y w) (a : y.Plays D z.invite (z.task y) j r) {i} {e : Role → Entry T} : ∀ l ∈ y.olds, j ≠ l →
    ((y.leaf l j).tagKey, D.H (.tag i j l r.th (y.leaf j l).ct (e l))) ∈ (s.tag D (r.tags i (r.others.map fun l => (l, e l)))).logs.tags := fun l hl ne =>
  List.mem_append_right _ (List.mem_map.2 ⟨_, a.tags (mem_olds.1 hl).2 (h.peer (mem_olds.1 hl).2 ne.symm (.inl (mem_olds.1 hl).1))
    (List.mem_map.2 ⟨l, a.rows.2.2 ▸ List.mem_filter.2 ⟨hl, by simpa using ne.symm⟩, rfl⟩), rfl⟩)
theorem Move.Base.hears {w : Stage T X} (h : z.Base D C A S y w) {i l e} (a : y.Plays D z.invite (z.task y) j r) (heard : z.Heard D y i r.th l e s)
    (hj : j ∈ y.olds) (g : z.good j = true) {x} (hx : x ∈ l) (c : x ∈ y.cast) (ne : x ≠ j) : r.Hears D s i x (e x j) :=
  (a.hears c (h.peer c ne (.inr (mem_olds.1 hj).1))).2 (heard j hj g x hx ne)
theorem Talk.Plays.waits (a : y.Plays D z.invite (z.task y) j r) (h : r.step = 4 ∨ r.step = 7 ∨ r.step = 8 ∨ r.step = 9) : r.Waits := by
  simpa only [Run.Waits, a.invite] using h
theorem Move.Has.waits {P : Run T → Prop} (h : z.Has D S y j P s) (e : ∀ r, P r → r.step = 4 ∨ r.step = 7 ∨ r.step = 8 ∨ r.step = 9) :
    z.Has D S y j (·.Waits) s := let ⟨r, a, b, c⟩ := h; ⟨r, a, b, b.waits (e r c)⟩

theorem ends_commit (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {c₄ c₅ rows}
    (next : z.Ends D C A S q' (z.atShare D C A y b (z.th D y b c₄ c₅ rows) (c₄.headD 0) rows) fun _ => z.AtShare D C A S y b (z.th D y b c₄ c₅ rows) (c₄.headD 0) rows) :
    z.Ends D C A S (q + q') (z.atCommit D C A y b c₄ c₅ rows) fun _ => z.AtCommit D C A S y b c₄ c₅ rows := by
  let G (j : Role) (s : State T) := ∀ l ∈ y.olds, j ≠ l → ((y.leaf l j).tagKey, D.H (.tag 6 j l (z.th D y b c₄ c₅ rows) (y.leaf j l).ct .empty)) ∈ s.logs.tags
  refine Move.Ends.le (Move.Ends.round hA (.doAll fun _ => rfl) (fun _ _ _ => rfl) (Mid := fun r _ w => z.Base D C A S y w ∧ Just S A z.good y.cast (refused r) ∧
    (refused r = [] → ∀ j ∈ y.cast, z.good j = true → z.Has D S y j (z.Fixed y b (z.th D y b c₄ c₅ rows) (c₄.headD 0) rows) w.2.1 ∧ G j w.2.1))
    (fun t w r w₁ w₂ h e₁ e₂ _ => ?_) fun r s m => .stopIf (fun _ _ h => ⟨h.1.1, h.1.2.1⟩) fun no => .blame hD.names (s := s) (m := m) (from_ := y.cast) (e := fun _ _ => .empty)
      (fun l i hi => by simp only [decide_eq_true_eq, hi, true_and]) (fun _ h => h) (fun t w ⟨⟨a, _, c⟩, e⟩ => ⟨a, (congrArg State.logs e :), fun j hj g =>
        (c no j (mem_olds.1 hj).2 g).1.waits fun _ h => .inr (.inl h.1), fun j hj g => (c no j hj g).2⟩)
      (next.imp fun t w ⟨⟨⟨a, _, c⟩, _⟩, e⟩ => ⟨a, fun j hj g => (c no j hj g).1, e⟩)) (by omega)
  obtain ⟨a₁, -, a₂, -, a₃⟩ := h.round hD.names e₁ e₂ h.nodup (fun _ h => h) (fun _ => ⟨rfl, rfl, fun _ _ e => e⟩) (F := fun _ => True) (G := G)
    (Q := fun _ _ => z.Fixed y b (z.th D y b c₄ c₅ rows) (c₄.headD 0) rows) (fun j a g _ => h.runs j a g) trivial (fun _ _ _ h => h)
    (fun j s s' c g l a n => c.tags (g l a n)) fun j hj g k s r _ live plays ⟨st, th, seals, coin, own⟩ => by
      obtain ⟨ro, sets, -⟩ := plays.rows
      have ring := h.ring hj g
      have := h.lens; have := h.sym; have := h.zero
      have nx := Run.Next.commit (D := D) (st := s) (p := z.invite.owner j) (n := y.num j) (c := c₅) (row := rows) st ro h.len (by rwa [sets])
        (by rwa [sets, ring]) (by rwa [sets, ring]) (by rwa [ring, plays.me])
      simp only [step, commit, live.rows st ro, pure_bind]
      rw [guard_pass (by rw [sets, ring]; exact ⟨h.len, h.lens, h.sym, h.zero⟩), guard_pass (by rwa [ring, plays.me])]
      exact passes rfl nx putRun_run ⟨rfl, by simp only [th, sets], seals, coin, by simp only [sets]⟩
        (by simpa only [th, sets] using h.sends (s := s.putRun _ _ _) (plays.next nx) (e := fun _ => .empty) (i := 6))
  exact ⟨a₁, a₂, fun no j hj g => (a₃ j hj g).elim (fun c => (c.2.1 no).elim) fun ⟨_, _, c⟩ => c⟩
theorem fair_vector {r m} {test : Role → T.V → Bool} {Q : Role → T.V → Prop} (h : ∀ j ∈ y.olds, z.good j = true →
    (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ x, sentBy r j = some [ofVec x] ∧ Q j x) (ok : ∀ j ∈ y.olds, z.good j = true → ∀ x, Q j x → test j x = true) :
    Just S A z.good y.cast (judge y.olds (z.vector A r m ·.index) test) := (Just.judge fun j hj g => by
  obtain ⟨_ | _, j⟩ := j
  · refine (h _ hj g).imp (fun ⟨a, b⟩ => ⟨?_, b⟩) fun ⟨x, a, b⟩ => ⟨x, ?_, ok _ hj g x b⟩ <;> simp only [Move.vector, good_old.1 g, if_true, old, a] <;> rfl
  · cases (mem_olds.1 hj).1).mono fun _ h => (mem_olds.1 h).2
theorem vector_of {r m} {test : Role → T.V → Bool} (h : judge y.olds (z.vector A r m ·.index) test = []) {i} (hi : i ∈ y.S) :
    ∃ x, z.vector A r m i = some x ∧ test (old i) x = true := (passes_judge (mem_olds.2 ⟨rfl, mem_S.1 hi⟩)).1 (by rw [h]; nofun)
theorem mem_rest (a : y.Plays D z.invite (z.task y) j r) {l} (h : l ∈ r.others ++ roles ∅ r.sets.2) (old : j.new = false) : l ∈ y.cast ∧ l ≠ j := by
  rw [a.rows.2.2, a.rows.2.1] at h
  rcases List.mem_append.1 h with h | h
  · exact ⟨(mem_olds.1 (List.mem_filter.1 h).1).2, by simpa using (List.mem_filter.1 h).2⟩
  · exact ⟨(mem_news.1 h).2, fun e => by simpa [e, old] using (mem_news.1 h).1⟩
theorem ends_share (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {th γ rows}
    (next : ∀ c, z.Ends D C A S q' (z.atEcho D C A y b th γ rows c) fun _ => z.AtEcho D C A S y b th γ rows c) :
    z.Ends D C A S (q + q') (z.atShare D C A y b th γ rows) fun _ => z.AtShare D C A S y b th γ rows := by
  let G (j : Role) (x : T.V) (s : State T) := ∀ l ∈ y.olds, j ≠ l →
    ((y.leaf l j).tagKey, D.H (.tag 7 j l th (y.leaf j l).ct (.vec ((z.ring D).spread (z.K.f + 1) x l.index)))) ∈ s.logs.tags
  let Q (w : Stage T X) (F : T.A → T.V) (j : Role) (x : T.V) := x = F ((z.ring D).pt j.index) ∧
    z.Has D S y j (fun r => r.step = 8 ∧ r.th = th ∧ r.point - r.mask.1 = x) w.2.1 ∧ G j x w.2.1
  refine Move.Ends.le (q := 0 + (q + q')) (Move.Ends.round hA (.doAll fun _ => rfl) (fun _ _ _ => rfl) (Mid := fun r _ w => z.Base D C A S y w ∧
    z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1 ∧ ∃ F, Deg z.K.f F ∧ ∀ j ∈ y.olds, z.good j = true →
      (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ x, sentBy r j = some [ofVec x] ∧ Q w F j x)
    (fun t w r w₁ w₂ h e₁ e₂ good => ?_) fun r s m => .stopIf (fun _ _ ⟨⟨a, _, _, _, c⟩, _⟩ => ⟨a, fair_vector c fun _ _ _ _ _ => rfl⟩) fun all => ?_) (by omega)
  · have (j : Role) : ∃ x, j ∈ y.cast → z.good j = true → z.Has D S y j (fun r => z.Fixed y b th γ rows r ∧ r.point - r.mask.1 = x) w.2.1 := by
      by_cases c : j ∈ y.cast ∧ z.good j = true
      · obtain ⟨r, a, b, c⟩ := h.runs j c.1 c.2; exact ⟨_, fun _ _ => ⟨r, a, b, c, rfl⟩⟩
      · exact ⟨0, fun a b => (c ⟨a, b⟩).elim⟩
    choose d hd using this
    obtain ⟨a₁, -, -, a₂, a₃⟩ := h.roundAt hD.names e₁ e₂ (roles_nodup ..) (fun _ h => (mem_olds.1 h).2) (fun _ => ⟨rfl, rfl, fun _ _ e => e⟩)
      (F := z.Heard D y 6 th y.cast fun _ _ => .empty) (G := fun j => G j (d j))
      (Q := fun j o r => o = [ofVec (d j)] ∧ r.step = 8 ∧ r.th = th ∧ r.point - r.mask.1 = d j) (fun j a g _ => hd j (mem_olds.1 a).2 g) h.heard
      (fun _ _ c h => h.before c) (fun j s s' c g l a n => c.tags (g l a n)) fun j hj g k s r heard live plays ⟨⟨st, th', _⟩, val⟩ => by
        have old : r.me.new = false := plays.me ▸ (mem_olds.1 hj).1
        have hears : ∀ l ∈ r.others ++ roles ∅ r.sets.2, r.Hears D s 6 l .empty := fun l hl => let ⟨a, b⟩ := mem_rest plays hl (mem_olds.1 hj).1
          h.hears (e := fun _ _ => .empty) plays (th' ▸ heard) hj g a a b
        simp only [step, openShare, live.rows st plays.rows.1, pure_bind]
        rw [guard_pass ⟨old, hears⟩]
        exact passes rfl (.openShare st plays.rows.1 old hears) putRun_run ⟨by rw [val], rfl, th', val⟩ (by
          rw [h.ring (mem_olds.1 hj).2 g, val]; exact fun l a n => by
            simpa only [th'] using h.sends plays (e := fun l => .vec ((z.ring D).spread (z.K.f + 1) (d j) l.index)) l a n)
    obtain ⟨F, deg, hF⟩ := good (z.form D y (old 0)).rid z.K z.K'
    refine ⟨a₁, fun j hj g => (h.runs j (mem_news.1 hj).2 g).lasts (a₂ j (mem_news.1 hj).2 (fun c => by simpa [(mem_news.1 hj).1] using (mem_olds.1 c).1) g),
      F, deg, fun j hj g => (a₃ j hj g).imp (fun c => ⟨c.1, c.2.2⟩) fun ⟨o, u, r, live, alive, plays, ⟨o', st, th', val⟩, v⟩ =>
        ⟨_, o' ▸ u, ?_, ⟨r, alive, plays, st, th', val⟩, v⟩⟩
    rw [← val, hF _ _ r live.run plays.rid plays.rows.1 st, plays.me]
  have own {w F i} (c : ∀ j ∈ y.olds, z.good j = true → (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ x, sentBy r j = some [ofVec x] ∧ Q w F j x)
      (hi : i ∈ y.S) (g : i ∈ z.G) : Q w F (old i) ((z.vector A r m i).getD 0) := by
    obtain ⟨x, e, -⟩ := vector_of all hi
    obtain ⟨a, -⟩ | ⟨x, a, b⟩ := c _ (mem_olds.2 ⟨rfl, mem_S.1 hi⟩) (good_old.2 g) <;> simp only [Move.vector, g, if_true, a] at e ⊢
    · cases e
    · exact b
  dsimp only
  split
  next c found =>
    have meets {w} (h : z.Base D C A S y w) : c.length = z.K.f + 1 ∧ ∃ Z ⊆ y.S, (z.K.Ok D → z.K.N - z.K.f ≤ #Z) ∧ ∀ j ∈ Z, (z.vector A r m j).getD 0 = poly c ((z.ring D).pt j) := by
      rcases Option.or_eq_some_iff.1 found with e | ⟨-, e⟩
      · obtain ⟨a, Z, u, v, x⟩ := decode_some e; exact ⟨a, Z, u, fun ok => (ok.threshold_eq.1 ▸ h.many).trans v, x⟩
      · obtain ⟨a, Z, u, v, x⟩ := decode_some e; exact ⟨a, Z, u, fun _ => v, x⟩
    refine .stopIf (fun _ w ⟨⟨a, _, F, deg, h⟩, _⟩ => ⟨a, fair_vector h fun j hj g x u => decide_eq_true ?_⟩) fun fits => .blame hD.names (s := s) (m := m)
      (n := 7) (th := th) (from_ := y.olds) (e := fun i l => .vec ((z.ring D).spread (z.K.f + 1) ((z.vector A r m i.index).getD 0) l.index))
      (fun l i hi => by simp only [decide_eq_true_eq, mem_olds, hi, and_true]) (fun _ h => (mem_olds.1 h).2) (fun t w ⟨⟨a, _, F, _, h⟩, e⟩ => ?_)
      ((next c).imp fun t w ⟨⟨⟨a, news, F, _, h⟩, _⟩, e⟩ => ?_)
    · obtain ⟨len, Z, sub, many, met⟩ := meets a
      obtain ⟨ok, all, few⟩ := a.olds (mem_olds.1 hj).2 g
      rw [u.1]
      refine (hD.rings _).deg_unique (Q := Z ∩ z.G) (ok.lines (inter_subset_left.trans (sub.trans all))).points ?_ deg (.poly len.le) (fun i hi => ?_) _
      · have := card_le_card (sdiff_subset_sdiff sub (Subset.refl z.G)); have := card_sdiff_add_card_inter Z z.G
        have := many ok; have := ok.2.2.1; omega
      · exact (own h (sub (mem_inter.1 hi).1) (mem_inter.1 hi).2).1.symm.trans (met i (mem_inter.1 hi).1)
    · have own {j : Role} (hj : j ∈ y.olds) (g : z.good j = true) : Q w F j ((z.vector A r m j.index).getD 0) := by
        obtain ⟨_ | _, j⟩ := j
        exacts [own h (mem_S.2 (mem_olds.1 hj).2) (good_old.1 g), nomatch (mem_olds.1 hj).1]
      exact ⟨a, (congrArg State.logs e :), fun j hj g => (own hj g).2.1.waits fun _ h => .inr (.inr (.inl h.1)), fun j hj g => (own hj g).2.2⟩
    · have val {j : Role} (hj : j ∈ y.olds) : (z.vector A r m j.index).getD 0 = poly c ((z.ring D).pt j.index) := by
        obtain ⟨x, u, v⟩ := (passes_judge hj).1 (by rw [fits]; nofun)
        rw [u, of_decide_eq_true v]; rfl
      refine ⟨a, news, (meets a).1, fun j hj g => ?_, fun l hl g i hi ne => by simpa only [val hi] using e l hl g i hi ne⟩
      obtain ⟨_ | _, j⟩ := j
      exacts [(own h (mem_S.2 (mem_olds.1 hj).2) (good_old.1 g)).2.1.imp fun r c => ⟨c.1, c.2.1, c.2.2.trans (val hj)⟩, nomatch (mem_olds.1 hj).1]
  next none =>
    refine .pure fun t w _ ⟨⟨a, _, F, deg, h⟩, _⟩ => a.halt (Fair.nil.just) fun p timely _ => ?_
    have sub : z.G ⊆ y.S := fun i hi => mem_S.2 (a.goes p timely (good_old.2 hi))
    obtain ⟨ok, -, -, -, lines, -⟩ := a.sizes p
    have many := (a.ready p).1.2.2.1
    rcases c : decode (z.ring D) z.K.f (z.K.N - z.K.f) y.S fun i => (z.vector A r m i).getD 0 with _ | c'
    · exact decode_none (hD.rings _) c deg sub (ok.lines lines).points (by have := ok.2.2.1; omega) many fun j hj => (own h (sub hj) hj).1
    · rw [c] at none
      exact none _ (Option.some_get (by simp)).symm

end KeyMoves
