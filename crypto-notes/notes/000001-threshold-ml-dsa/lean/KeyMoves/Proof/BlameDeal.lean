import KeyMoves.Proof.BlameRules

/-! # The task and the deal -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem Sure.map {α β : Type} {c : Code T α} (f : α → β) (h : Sure c) : Sure (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ _ => .pure _
theorem sure_dealt (R seed f f' l) : Sure (dealt D R seed f f' l) := by
  unfold dealt; dsimp only; split
  · exact .bind (.mapM fun _ _ => .map _ (.mapM fun _ _ => .map _ (.read _ _))) fun _ _ => .pure _
  · exact .bind (.map _ (.read _ _)) fun _ _ => .bind (.mapM fun _ _ => .map _ (.read _ _)) fun _ _ => .bind (.mapM fun _ _ => .map _ (.read _ _)) fun _ _ => .pure _
theorem sure_pads (r : Run T) (l i j c) : Sure (r.pads D l i j c) := .bind (.mapM fun _ _ => .map _ (.read _ _)) fun _ _ => .bind (.read _ _) fun _ _ => .pure _
theorem sure_deal {old new} (live : s.Live D p n r) (step : r.step = 2) (rows : r.Rows old new) (me : r.me.new = false) : Sure (deal D s p n) :=
  .is (live.rows step rows) (.guard me (.bind (.mapM fun _ _ => .bind (sure_dealt _ _ _ _ _) fun _ _ => .bind (sure_pads _ _ _ _ _) fun _ _ => .pure _) fun _ _ => .pure _))
theorem val_deal {old new} (live : s.Live D p n r) (step : r.step = 2) (rows : r.Rows old new) (me : r.me.new = false) :
    val t (deal D s p n) = some (((r.others ++ roles ∅ r.sets.2).map fun l =>
      let x := dealtV D t (D.at p) (.seed p n) old.f new.f l; let y := r.padsV D t l r.me l x.1.length
      (List.zipWith (· + ·) x.1 y.1).map ofCell ++ if l.new then [] else [ofCheck (x.2 + y.2)]).flatten, s.putRun p n (some { r with step := 3 })) := by
  simp only [deal, live.rows step rows, pure_bind, val_bind, val_guard, me, if_true, Option.bind_some]
  rw [val_mapM t _ _ _ fun l _ => by simp only [val_bind, val_dealt, val_pads, Option.bind_some, val_pure]; rfl]
  rfl
theorem drop_chunks {V : Type} {ls : List Role} {l} {chunk : Role → List V} {w : Role → ℕ} {test : Role → Bool} (ht : ∀ i, test i = true ↔ i ≠ l)
    (len : ∀ i ∈ ls, (chunk i).length = w i) (hl : l ∈ ls) : ∃ rest, (ls.map chunk).flatten.drop ((ls.takeWhile test).map w).sum = chunk l ++ rest := by
  induction ls with
  | nil => cases hl
  | cons a ls ih =>
    by_cases e : a = l
    · subst e; exact ⟨_, by rw [List.takeWhile_cons_of_neg (by simp [ht])]; rfl⟩
    · obtain ⟨rest, h⟩ := ih (fun i hi => len i (.tail _ hi)) ((List.mem_cons.1 hl).resolve_left (Ne.symm e))
      refine ⟨rest, ?_⟩
      rw [List.takeWhile_cons_of_pos ((ht a).2 e), List.map_cons, List.map_cons, List.flatten_cons, List.sum_cons, ← len a (.head _), ← List.drop_drop, List.drop_left, h]
theorem dealTo_flatten {ls : List Role} {l f'} {a : Role → List (Cell T)} {c : Role → T.B} (len : ∀ i ∈ ls, (a i).length = if i.new then f' + 1 else 1) (hl : l ∈ ls) :
    dealTo ls f' (ls.map fun l => (a l).map ofCell ++ if l.new then [] else [ofCheck (c l)]).flatten l = (a l, if l.new then 0 else c l) := by
  obtain ⟨rest, h⟩ := drop_chunks (chunk := fun l => (a l).map ofCell ++ if l.new then [] else [ofCheck (c l)]) (w := fun i => if i.new then f' + 1 else 2)
    (test := fun i => decide (i ≠ l)) (fun _ => decide_eq_true_iff) (fun i hi => by have := len i hi; cases e : i.new <;> simp_all) hl
  have n := len l hl
  simp only [dealTo, h]
  cases e : l.new <;> simp only [e, Bool.false_eq_true, if_false, if_true] at n ⊢
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 n
    simp [hx, ofCell, ofCheck]
  · rw [List.append_nil, List.take_left' (by simpa using n)]
    simp [ofCell, Function.comp_def]
theorem Move.Start.takes {w : Stage T X} (h : z.Start D C A S y w) (s : S) (g : z.good j = true) :
    z.invite.Takes D (w.2.1.place (z.invite.owner j)).gen (z.task y) := by
  obtain ⟨tr, c⟩ := h.reached
  obtain ⟨⟨-, a₂, -, a₄⟩, ⟨-, b₂, -, b₄⟩, -, -, -, c₄, -⟩ := h.ready s
  obtain ⟨_ | _, j⟩ := j
  · obtain ⟨G, u, v⟩ := a₄ j (good_old.1 g)
    exact ⟨G, u, v, by rw [(c.gen_ok (.head _) u).2.1, ← (c.seat_ok (.head _) (a₂ j (good_old.1 g)).1).2.2.1], h.many, h.many'⟩
  · obtain ⟨G, u, v⟩ := b₄ j (good_new.1 g)
    exact ⟨G, u, v, by rw [(c.gen_ok (.head _) u).2.1, ← (c.seat_ok (.head _) (b₂ j (good_new.1 g)).1).2.2.1, c₄], h.many, h.many'⟩
theorem Reached.ring {w : State T × (ℕ → T.V)} (h : Reached D C w) (a : z.invite.Takes D (w.1.place p).gen (z.task y)) : D.at p = z.ring D :=
  let ⟨_, c⟩ := h; let ⟨_, u, _, v, _⟩ := a; congrArg D.rings ((c.gen_ok (.head _) u).2.1.symm.trans v)
theorem Talk.Plays.padsV {v task l i i' c} (a : y.Plays D v task j r) (m : l ∈ y.cast) (e : l ∈ v.peers j) :
    r.padsV D t l i i' c = (y.replay D v task j).padsV D t l i i' c := by simp only [Run.padsV, a.key m e, a.rid]

/-- What the old role has sent is the deal of its seed. -/
def Move.Gave (D : Design T) (z : Move T) (y : Talk T) (t : Pos T → Val T) (i : ℕ) (o : List (Val T)) : Prop := ∀ l ∈ y.cast, l ≠ old i →
  dealTo (y.olds.filter (· ≠ old i) ++ roles ∅ y.S') z.K'.f o l =
    (List.zipWith (· + ·) (dealtV D t (z.ring D) (.seed (z.invite.owner (old i)) (y.num (old i))) z.K.f z.K'.f l).1 (z.pad D y t i l).1,
      if l.new then 0 else (dealtV D t (z.ring D) (.seed (z.invite.owner (old i)) (y.num (old i))) z.K.f z.K'.f l).2 + (z.pad D y t i l).2)
theorem old_of {j : Role} (h : j ∈ y.olds) : ∃ i ∈ y.S, j = old i := by
  obtain ⟨_, j⟩ := j
  cases (mem_olds.1 h).1
  exact ⟨j, mem_S.2 (mem_olds.1 h).2, rfl⟩
theorem ends_deal (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q)
    (next : ∀ seed dealOf, z.Ends D C A S q' (z.atBind D C A y seed dealOf) (z.AtBind D C A S y seed dealOf)) :
    z.Ends D C A S (q + q') (z.atDeal D C A y) fun _ w => z.Start D C A S y w ∧ Talked D A S z.invite z.good y w.2.1 := by
  have hH := hD.names
  let Took (j : Role) (s : State T) := D.at (z.invite.owner j) = z.ring D ∧ z.Has D S y j (fun r => r.step = 2 ∧ r.th = r.rid) s
  let May (j : Role) (s : State T) := Took j s ∨ ¬ S ∧ ∃ r, Alive D S (z.invite.owner j) (y.num j) r s ∧ r.step = 1
  refine Move.Ends.le (Enacts.bind (Mid := fun _ _ => True) ((Acted.doAll fun _ => rfl).shows (Post := fun _ r₀ w => z.Start D C A S y w ∧
    Just S A z.good y.cast (refused r₀) ∧ (∀ j ∈ y.cast, z.good j = true → A.late w.1 j = false → May j w.2.1) ∧
    (refused r₀ = [] → ∀ j ∈ y.cast, z.good j = true → Took j w.2.1)) fun t w r₀ w' _ ⟨base, said⟩ e _ => ?_)
    (fun _ _ _ _ _ => trivial) fun r₀ => Move.Ends.round (q' := q') hA (Acted.doAll fun _ => rfl) (fun _ _ _ => rfl)
      (Mid := fun r t w => z.Start D C A S y w ∧ Just S A z.good y.cast (refused r₀) ∧ (refused r₀ = [] → (∀ j ∈ y.cast, z.good j = true →
        D.at (z.invite.owner j) = z.ring D) ∧ z.Runs D S y (roles ∅ y.S') (fun _ r => r.step = 2 ∧ r.th = r.rid) w.2.1) ∧ ∀ j ∈ y.olds, z.good j = true →
        (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨
          ∃ o, sentBy r j = some o ∧ z.Has D S y j (fun r => r.step = 3 ∧ r.th = r.rid) w.2.1 ∧ z.Gave D y t j.index o)
      (fun t w r w₁ w₂ ⟨base, no, may, took⟩ e₁ e₂ _ => ?_) fun r s m => ?_) (by omega)
  · obtain ⟨a, b, c, d, f⟩ := e.tasksMay hH base.reached said (fun _ => mem_cast) fun s j _ g => base.takes s g
    have yes {j o} (hj : j ∈ y.cast) (g : z.good j = true) (e : r₀.lookup j = some o) : (o = none ∧ (S → ∃ x j, A.late x j = true) ∧
        (A.late w.1 j = false → May j w'.2.1)) ∨ o.isSome ∧ Took j w'.2.1 := by
      have := f j hj g
      split at this <;> rename_i late
      · exact .inl ⟨Option.some.inj (e.symm.trans this), fun _ => ⟨_, _, late⟩, by simp [late]⟩
      · rcases this with ⟨u, v, x⟩ | ⟨_, u, r, v, x, p, th, k⟩ <;> cases e.symm.trans u
        exacts [.inl ⟨rfl, (absurd · v), fun _ => .inr ⟨v, x⟩⟩, .inr ⟨rfl, a.ring k, r, .inl v, p, x, th⟩]
    have some {j} (hj : j ∈ y.cast) (g : z.good j = true) : ∃ o, r₀.lookup j = some o := by
      have := f j hj g
      split at this
      exacts [⟨_, this⟩, this.elim (⟨_, ·.1⟩) fun ⟨_, u, _⟩ => ⟨_, u⟩]
    refine ⟨base.calm a c, fun x hx => ?_, fun j hj g late => ?_, fun e j hj g => ?_⟩
    · obtain ⟨u, g, v, p⟩ := (d x).1 hx
      exact ⟨u, fun _ => ⟨p, ((yes u g v).resolve_right (nomatch ·.1)).2.1⟩⟩
    · obtain ⟨o, e⟩ := some hj g
      exact (yes hj g e).elim (·.2.2 (b ▸ late)) (.inl ·.2)
    · obtain ⟨o, u⟩ := some hj g
      exact ((yes hj g u).resolve_left fun c => List.not_mem_nil (e ▸ (d (j, false)).2 ⟨hj, g, c.1 ▸ u, rfl⟩)).2
  · obtain ⟨a₁, -, a₂, -, done⟩ := e₁.doAllMay hH base.reached base.apart (roles_nodup ..) (fun j h => (mem_olds.1 h).2) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
      (E := ¬ S) (P := May) (Q := fun j o s => z.Has D S y j (fun r => r.step = 3 ∧ r.th = r.rid) s ∧ z.Gave D y t j.index o)
      (fun j h => may j (mem_olds.1 h).2) (fun j s s' k => .imp (.imp_right (·.kept k)) (.imp_right fun ⟨r, a, b⟩ => ⟨r, a.lasts k.lasts, b⟩))
      (fun j o s s' k => .imp_left (·.kept k)) fun j hj g k s tr trace p => by
        obtain ⟨ring, r, alive, plays, step, th⟩ | ⟨no, r, live, step⟩ := p
        swap
        · refine ⟨fun _ => no, fun o s' e => ?_⟩
          cases Can.did e.can with | deal live' next =>
          cases (live.resolve_right (·.2.not_live live')).run.symm.trans live'.run; cases next; omega
        obtain ⟨i, -, rfl⟩ := old_of hj
        obtain ⟨rows, sets, others⟩ := plays.rows
        have me : r.me.new = false := by rw [plays.me]; rfl
        refine ⟨fun no p => sure_deal (alive.live p) step rows me no.can, fun o s' e => ?_⟩
        have live := alive.resolve_right fun c => let ⟨_, l⟩ := (Can.did e.can).touched ⟨rfl, rfl⟩ rfl; c.2.not_live l
        have kept := (Can.did e.can).kept hH trace (p := z.invite.owner (old i)) (n := none) ⟨nofun, nofun⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((val_deal live step rows me).symm.trans ((plain_step D C k s (.deal ..)).leads_on.1 e)))
        refine ⟨⟨_, .inl (kept.lives live putRun_run), plays.next (s := s) (p := z.invite.owner (old i)) (n := y.num (old i)) (.deal step rows me), rfl, th⟩, fun l hl ne => ?_⟩
        have mem : l ∈ y.olds.filter (· ≠ old i) ++ roles ∅ y.S' := by
          cases e : l.new
          exacts [List.mem_append_left _ (List.mem_filter.2 ⟨mem_olds.2 ⟨e, hl⟩, decide_eq_true ne⟩), List.mem_append_right _ (mem_news.2 ⟨e, hl⟩)]
        rw [others, sets, ring]
        refine (dealTo_flatten (fun i _ => by simp only [List.length_zipWith, length_padsV, min_self, length_dealtV]) mem).trans ?_
        simp only [plays.padsV hl (base.peer (j := old i) hl ne (.inr rfl)), plays.me, length_dealtV]; rfl
    obtain ⟨b₁, b₂⟩ := e₂.gapMay hH a₁ base.steady
    refine ⟨base.still b₁ (a₂.none.still.trans b₂.none), no, fun e => ⟨fun j hj g => (took e j hj g).1, fun j hj g => ?_⟩, fun j hj g => ?_⟩
    · obtain ⟨new, cast⟩ := mem_news.1 hj
      have := a₂.kept j (base.invited j cast) g
      rw [if_pos ⟨cast, fun c => by simp [(mem_olds.1 c.1).1] at new⟩] at this
      exact (took e j cast g).2.lasts (this.lasts.trans (b₂.lasts j (base.invited j cast) g))
    · have := done j hj g
      split at this
      · exact .inl ⟨by rw [sentBy, this]; rfl, fun _ => ⟨_, _, ‹_›⟩⟩
      · exact this.imp (fun ⟨u, v, _⟩ => ⟨by rw [sentBy, u]; rfl, (absurd · v)⟩) fun ⟨o, u, v, x⟩ =>
          ⟨o, by rw [sentBy, u]; rfl, v.lasts (b₂.lasts j (base.invited j (mem_olds.1 hj).2) g), x⟩
  have form {i} (g : i ∈ z.G) {M : Type} {a b : M} : (if i ∈ z.G then a else b) = a := if_pos g
  refine Enacts.ite (fun ne => .pure fun t w _ a => ?_) fun e => (next _ _).imp fun t w a => ?_
  · obtain ⟨⟨base, fair, -, sent⟩, -⟩ := a
    refine base.halt (fair.append ((Just.judge fun j hj g => ?_).mono fun j h => (mem_olds.1 h).2)) fun _ _ c => ne (List.append_eq_nil_iff.1 c).2
    have := sent j hj g
    obtain ⟨i, -, rfl⟩ := old_of hj
    rcases this with ⟨u, v⟩ | ⟨o, u, -, v⟩
    · exact .inl ⟨(form (good_old.1 g)).trans (congrArg (Option.map _) u), v⟩
    · refine .inr ⟨_, (form (good_old.1 g)).trans (congrArg (Option.map _) u), decide_eq_true fun l hl ne => (congrArg (·.1.length) (v l hl ne)).trans ?_⟩
      simp only [List.length_zipWith, length_padsV, min_self, length_dealtV]
  obtain ⟨⟨base, -, news, sent⟩, -⟩ := a
  obtain ⟨e₁, e₂⟩ := List.append_eq_nil_iff.1 (not_not.1 e)
  have pass {i} (hi : i ∈ y.S) := (passes_judge (mem_olds.2 ⟨rfl, mem_S.1 hi⟩ : old i ∈ y.olds)).1 (by rw [e₂]; exact List.not_mem_nil)
  have own {i} (hi : i ∈ y.S) (g : i ∈ z.G) := (sent (old i) (mem_olds.2 ⟨rfl, mem_S.1 hi⟩) (good_old.2 g)).resolve_left fun c => by
    obtain ⟨x, u, -⟩ := pass hi
    cases u.symm.trans ((form g).trans (congrArg (Option.map _) c.1))
  refine ⟨⟨base, (news e₁).1 _⟩, ⟨fun i hi l hl ne => ?_, fun i hi g => ?_, fun i hi g l hl ne => ?_⟩, fun j hj g => ?_⟩
  · obtain ⟨x, u, v⟩ := pass hi
    exact (congrArg (fun o : Option _ => ((o.map fun x : Key T × (Role → List (Cell T) × T.B) => x.2 l).getD ([], 0)).1.length) u).trans (of_decide_eq_true v l hl ne)
  · obtain ⟨o, u, -⟩ := own hi g
    simp only [g, if_true, u, Option.map_some, Option.getD_some]
  · obtain ⟨o, u, -, v⟩ := own hi g
    have := v l hl ne
    simp only [Move.clear, g, if_true, u, Option.map_some, Option.getD_some]
    exact ⟨congrArg Prod.fst this, fun c => (congrArg Prod.snd this).trans (if_neg (by simp [c]))⟩
  · obtain ⟨_ | _, j⟩ := j
    · obtain ⟨o, -, v, -⟩ := own (mem_S.2 hj) (good_old.1 g)
      exact v.imp fun _ h => ⟨h.2, h.1⟩
    · exact ((news e₁).2 _ (mem_news.2 ⟨rfl, hj⟩) g).imp fun _ h => ⟨h.2, h.1⟩

end KeyMoves
