import KeyMoves.Proof.BlameAlgebra

/-! # The coin and the lists of checks -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem guard_holds {P : Prop} [Decidable P] (h : P) : (guard P : Code T Unit) = pure () := if_pos h
/-- A step that reads nothing and passes. -/
theorem passes_pure {c : Step T} {o ok} (e : c = pure (o, s)) {Q : List (Val T) → State T → Prop} (h : Q o s) :
    Sure c ∧ ∀ o' s', Leads ok c.run (some (o', s')) → Q o' s' := by
  subst e; exact ⟨.pure _, fun _ _ e => by cases e; exact h⟩
theorem openCoin_eq {old new hash seals} (live : s.Live D p n r) (step : r.step = 4) (rows : r.Rows old new)
    (list : seals = listed r.sets.2 fun j => listed (new.all.erase j) (hash j))
    (sent : ∀ y ∈ seals, ∀ z ∈ y.2, ∀ k, z.2 = .honest k → k ∈ s.bound.map Prod.fst) (own : r.me.new = true → ∀ y ∈ r.seals, y ∈ seals)
    (heard : r.me.new = false → (∀ l ∈ r.others, r.Hears D s 3 l .empty) ∧ ∀ y ∈ seals, r.Hears D s 3 ⟨true, y.1⟩ (.seals y.2)) :
    openCoin D s p n hash = pure (if r.me.new then [] else [ofCheck r.share], s.putRun p n (some { r with step := 5, seals, th := D.H (.seals r.th seals) })) := by
  subst list
  unfold openCoin
  rw [live.rows step rows, pure_bind]
  dsimp only
  rw [guard_holds, pure_bind, guard_holds, pure_bind]
  · split
    exacts [own ‹_›, heard (Bool.eq_false_iff.2 ‹_›)]
  · intro y hy z hz k e
    refine sent y hy z hz k ?_
    split at e <;> cases e; assumption
theorem combine_eq {old new c} (live : s.Live D p n r) (step : r.step = 5) (rows : r.Rows old new) (len : c.length = old.f + 1)
    (own : r.me.new = false → poly c ((D.at p).pt r.me.index) = r.share) :
    combine D s p n c = pure (((if r.me.new then r.row else [r.mask]).map ((D.at p).Comb (c.headD 0))).map ofCheck,
      s.putRun p n (some { r with step := 6, coin := c.headD 0, th := D.H (.coins r.th c) })) := by
  unfold combine
  rw [live.rows step rows, pure_bind]
  dsimp only
  rw [guard_holds ⟨len, own⟩, pure_bind]

theorem ends_coin (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q)
    (replay : ∀ shares lists, z.Ends D C A S q' (z.replay D C A y b shares lists) (z.AtReplay D C A S y b shares lists))
    (next : ∀ shares c₄, z.Ends D C A S q' (z.atComb D C A y b shares c₄) (z.AtComb D C A S y b shares c₄)) :
    z.Ends D C A S ((y.cast.filter z.good).length + (q + q')) (z.atCoin D C A y b) (z.AtCoin D C A S y b) := by
  unfold Move.atCoin
  refine Move.Ends.round hA Acted.doAll' (fun _ _ _ => rfl) (Mid := fun r t w => z.Bound D C A S y b t w ∧ Just S A z.good y.cast (refused r) ∧
    ∀ j ∈ y.cast, z.good j = true → (sentBy r j = none ∧ refused r ≠ [] ∧ (S → ∃ x j, A.late x j = true)) ∨
      sentBy r j = some (if j.new then [] else [ofCheck (z.share D y t b j)]) ∧ z.Has D S y j (fun r => r.step = 5 ∧
        r.th = D.H (.seals (z.th₂ D y b.seed) (z.seals y b)) ∧ r.seals = z.seals y b ∧ z.Vals D y t b j r) w.2.1) (fun t w r w₁ w₂ h e e' _ => ?_) fun r s m => ?_
  · obtain ⟨a₁, a₂, a₃, -, a₄⟩ := h.toBase.round hD.names e e' h.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
      (F := fun s => z.Sealed D y t b s ∧ z.Heard D y 3 (z.th₂ D y b.seed) y.cast
        (fun i _ => if i.new then .seals (listed (z.K'.all.erase i.index) (b.hash i.index)) else .empty) s)
      (Q := fun j o r => o = (if j.new then [] else [ofCheck (z.share D y t b j)]) ∧ r.step = 5 ∧
        r.th = D.H (.seals (z.th₂ D y b.seed) (z.seals y b)) ∧ r.seals = z.seals y b ∧ z.Vals D y t b j r) (G := fun _ _ => True)
      (fun j a g _ => h.runs j a g) ⟨h.sealed, h.heard⟩ (fun _ _ c f => ⟨f.1.before c, f.2.before c⟩) (fun _ _ _ _ _ => trivial)
      fun j hj g k s r ⟨sealed, heard⟩ live plays ⟨step, th, vals, seals⟩ => by
        obtain ⟨rows, sets, others⟩ := plays.rows
        have list : z.seals y b = listed r.sets.2 fun j => listed (z.K'.all.erase j) (b.hash j) := by rw [sets]
        have sent : ∀ u ∈ z.seals y b, ∀ x ∈ u.2, ∀ k, x.2 = .honest k → k ∈ s.bound.map Prod.fst := fun u hu x hx k e => by
          obtain ⟨a, c⟩ := mem_listed.1 hu
          rw [c] at hx
          obtain ⟨a', c'⟩ := mem_listed.1 hx
          exact sealed.sent _ a _ a' k (c' ▸ e)
        have own : r.me.new = true → ∀ u ∈ r.seals, u ∈ z.seals y b := fun e u hu => by
          rw [plays.me] at e
          rw [seals e, List.mem_singleton] at hu
          exact hu ▸ mem_listed.2 ⟨mem_S'.2 (by rw [← e]; exact hj), rfl⟩
        have hears : r.me.new = false → (∀ l ∈ r.others, r.Hears D s 3 l .empty) ∧ ∀ u ∈ z.seals y b, r.Hears D s 3 ⟨true, u.1⟩ (.seals u.2) := fun e => by
          rw [plays.me] at e
          have one (l) (hl : l ∈ y.cast) (ne : l ≠ j) := (plays.hears (s := s) hl (h.toBase.peer hl ne (.inr e))).2 (th ▸ heard j (mem_olds.2 ⟨e, hj⟩) g l hl ne)
          refine ⟨fun l hl => ?_, fun u hu => ?_⟩
          · rw [others, List.mem_filter, mem_olds] at hl
            simpa only [hl.1.1, Bool.false_eq_true, if_false] using one l hl.1.2 (of_decide_eq_true hl.2)
          · obtain ⟨a, c⟩ := mem_listed.1 hu
            rw [c]; exact one _ (mem_S'.1 a) (by rintro rfl; cases e)
        refine passes_pure (openCoin_eq live step rows list sent own hears) ⟨_, putRun_run, .openCoin step rows list sent own hears, ⟨?_, rfl, by rw [← th], rfl, vals⟩, trivial⟩
        rw [plays.me]; split
        · rfl
        · rw [Move.Vals, if_neg ‹_›] at vals; rw [vals.2]
    refine ⟨⟨a₁, h.dealt, h.sealed.before a₂⟩, a₃, fun j hj g => (a₄ j hj g).imp_right fun ⟨o, u, ⟨r, v, x, e, p⟩, _⟩ => ⟨e ▸ u, r, v, x, p⟩⟩
  dsimp only
  have said {t w i} (g : z.good (old i) = true) (e : sentBy r (old i) = some (if (old i).new then [] else [ofCheck (z.share D y t b (old i))])) :
      z.checks A r w (old i) = some [z.share D y t b (old i)] := by rw [Move.checks, if_pos g, e]; rfl
  refine Move.Ends.stopIf (fun t w ⟨⟨a, f, c⟩, _⟩ => ⟨a.toBase, f.append ((Just.judge fun j hj g => ?_).mono fun _ h => (mem_olds.1 h).2)⟩) fun out => ?_
  · obtain ⟨e, hj⟩ := mem_olds.1 hj
    obtain ⟨_, j⟩ := j; cases e
    rcases c _ hj g with ⟨u, -, v⟩ | ⟨u, -⟩
    exacts [.inl ⟨by rw [Move.checks, if_pos g, u]; rfl, v⟩, .inr ⟨_, said g u, rfl⟩]
  have no := (List.append_eq_nil_iff.1 out).1
  have own {t i} (e : sentBy r (old i) = some (if (old i).new then [] else [ofCheck (z.share D y t b (old i))])) (g : i ∈ z.G) :
      ((z.checks A r m (old i)).getD []).headD 0 = z.share D y t b (old i) := by rw [said (good_old.2 g) e]; rfl
  split
  · next c₄ e =>
    exact (next _ c₄).imp fun t w ⟨⟨a, _, c⟩, _⟩ => ⟨a, fun j hj g => ((c j hj g).resolve_left fun u => u.2.1 no).2,
      fun i hi g => own ((c _ (mem_S.1 hi) (good_old.2 g)).resolve_left fun u => u.2.1 no).1 g, (decode_all e).1, (decode_all e).2⟩
  · next e =>
    exact (replay _ none).imp fun t w ⟨⟨a, _, c⟩, _⟩ => ⟨a, fun j hj g => ((c j hj g).resolve_left fun u => u.2.1 no).2.imp fun _ p => by omega,
      fun i hi g => own ((c _ (mem_S.1 hi) (good_old.2 g)).resolve_left fun u => u.2.1 no).1 g, nofun, fun s f => true_shares hD a.toBase s e f.1⟩
theorem ends_comb (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {shares c₄}
    (replay : ∀ shares lists, z.Ends D C A S q' (z.replay D C A y b shares lists) (z.AtReplay D C A S y b shares lists))
    (next : ∀ c₅ rows, z.Ends D C A S q' (z.atCommit D C A y b c₄ c₅ rows) fun _ => z.AtCommit D C A S y b c₄ c₅ rows) :
    z.Ends D C A S (q + q') (z.atComb D C A y b shares c₄) (z.AtComb D C A S y b shares c₄) := by
  unfold Move.atComb
  refine Move.Ends.le (Move.Ends.round (q' := q') hA (Acted.doAll fun _ => rfl) (fun _ _ _ => rfl) (Mid := fun r t w => z.Bound D C A S y b t w ∧
    (∀ i ∈ y.S, i ∈ z.G → shares i = z.share D y t b (old i)) ∧ ∀ j ∈ y.cast, z.good j = true → (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨
      sentBy r j = some (((z.row D y t b j).map ((z.ring D).Comb (c₄.headD 0))).map ofCheck) ∧ z.Has D S y j (fun r => r.step = 6 ∧
        r.th = D.H (.coins (D.H (.seals (z.th₂ D y b.seed) (z.seals y b))) c₄) ∧ r.seals = z.seals y b ∧ r.coin = c₄.headD 0 ∧ z.Vals D y t b j r) w.2.1)
    (fun t w r w₁ w₂ h e e' _ => ?_) fun r s m => ?_) (by omega)
  · obtain ⟨a₁, a₂, -, -, a₄⟩ := h.toBase.round hD.names e e' h.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩) (F := fun _ => True)
      (Q := fun j o r => o = ((z.row D y t b j).map ((z.ring D).Comb (c₄.headD 0))).map ofCheck ∧ r.step = 6 ∧
        r.th = D.H (.coins (D.H (.seals (z.th₂ D y b.seed) (z.seals y b))) c₄) ∧ r.seals = z.seals y b ∧ r.coin = c₄.headD 0 ∧ z.Vals D y t b j r)
      (G := fun _ _ => True) (fun j a g _ => h.runs j a g) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      fun j hj g k s r _ live plays ⟨step, th, seals, vals⟩ => by
        have ring := h.toBase.ring hj g
        have own : r.me.new = false → poly c₄ ((D.at (z.invite.owner j)).pt r.me.index) = r.share := fun e => by
          rw [plays.me] at e ⊢
          obtain ⟨_, j⟩ := j; cases e
          rw [ring, ← h.fits j (mem_S.2 hj), h.own j (mem_S.2 hj) (good_old.1 g), vals.2]; rfl
        refine passes_pure (combine_eq live step plays.rows.1 h.len own) ⟨_, putRun_run, .combine step plays.rows.1 h.len own,
          ⟨?_, rfl, by rw [← th], seals, rfl, vals⟩, trivial⟩
        rw [plays.me, ring]; unfold Move.Vals at vals
        split <;> simp only [*, if_true, if_false, Bool.false_eq_true] at vals
        exacts [by rw [vals], by rw [vals.1]]
    exact ⟨⟨a₁, h.dealt, h.sealed.before a₂⟩, h.own, fun j hj g => (a₄ j hj g).imp (fun u => ⟨u.1, u.2.2⟩) fun ⟨o, u, ⟨r, v, x, e, p⟩, _⟩ => ⟨e ▸ u, r, v, x, p⟩⟩
  dsimp only
  have said {t j} (g : z.good j = true) (e : sentBy r j = some (((z.row D y t b j).map ((z.ring D).Comb (c₄.headD 0))).map ofCheck)) :
      z.checks A r m j = some ((z.row D y t b j).map ((z.ring D).Comb (c₄.headD 0))) := by
    rw [Move.checks, if_pos g, e, Option.map_some, List.map_map]; exact congrArg some (List.map_id _)
  refine Move.Ends.stopIf (fun t w ⟨⟨a, _, c⟩, _⟩ => ⟨a.toBase, .judge fun j hj g => (c j hj g).imp (fun u => ⟨by rw [Move.checks, if_pos g, u.1]; rfl, u.2⟩)
    fun u => ⟨_, said g u.1, by simp only [List.length_map, List.length_range, decide_true]⟩⟩) fun out => ?_
  have all (j) (hj : j ∈ y.cast) : ∃ x, z.checks A r m j = some x ∧ x.length = z.size j :=
    ((passes_judge hj).1 (by rw [out]; nofun)).imp fun _ u => ⟨u.1, of_decide_eq_true u.2⟩
  have came {j} (hj : j ∈ y.cast) (g : z.good j = true) {P : Prop} : ¬ (sentBy r j = none ∧ P) := fun u => by
    obtain ⟨x, e, -⟩ := all j hj
    rw [Move.checks, if_pos g, u.1] at e; cases e
  have back (no : ∀ t w, z.Base D C A S y w → S → ¬ ∀ j ∈ y.cast, (z.checks A r m j).getD [] =
      (z.rowOf D y j (z.clear D t b.seed · j)).map ((z.ring D).Comb (c₄.headD 0))) := (replay shares (some (c₄.headD 0, fun j => (z.checks A r m j).getD []))).imp
    (Inv' := fun t w => (z.Bound D C A S y b t w ∧ (∀ i ∈ y.S, i ∈ z.G → shares i = z.share D y t b (old i)) ∧ ∀ j ∈ y.cast, z.good j = true →
      (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ sentBy r j = some (((z.row D y t b j).map ((z.ring D).Comb (c₄.headD 0))).map ofCheck) ∧
        z.Has D S y j (fun r => r.step = 6 ∧ r.th = D.H (.coins (D.H (.seals (z.th₂ D y b.seed) (z.seals y b))) c₄) ∧ r.seals = z.seals y b ∧
          r.coin = c₄.headD 0 ∧ z.Vals D y t b j r) w.2.1) ∧ w.2.1.seen = s)
    fun t w ⟨⟨a, own, c⟩, _⟩ => ⟨a, fun j hj g => ((c j hj g).resolve_left (came hj g)).2.imp fun _ p => by omega, own,
      by rintro _ ⟨⟩ j hj g; dsimp only; rw [said g ((c j hj g).resolve_left (came hj g)).1]; rfl, fun s f => no t w a.toBase s (f.2 _ rfl)⟩
  split
  · next c₅ e =>
    refine .ite (fun fails => back fun t w a s f => fails ((true_lists hD a s f).2 c₅ e)) fun pass => (next c₅ _).imp fun t w g => ?_
    obtain ⟨⟨a, -, c⟩, -⟩ := g
    obtain ⟨len, fits⟩ := decode_all e
    refine ⟨a.toBase, fun j hj g => ?_, len, fun j hj => ?_, (not_not.1 pass).1, (not_not.1 pass).2⟩
    · obtain ⟨u, v⟩ := (c j hj g).resolve_left (came hj g)
      refine v.imp fun r' ⟨p₁, p₂, p₃, p₄, vals⟩ => ⟨p₁, p₂, p₃, p₄, ?_⟩
      obtain ⟨_ | _, j⟩ := j
      · show poly c₅ _ = _
        rw [← fits j (mem_S.2 hj), p₄, show z.checks A r m (old j) = _ from said g u, show z.row D y t b (old j) = _ from vals.1.symm]; rfl
      · show (z.checks A r m ⟨true, j⟩).getD [] = _
        rw [said g u, p₄, show r'.row = _ from vals]; rfl
    · obtain ⟨x, u, v⟩ := all _ (mem_S'.1 hj)
      rw [u]; exact v
  · next e => exact back fun t w a s f => let ⟨c, u⟩ := (true_lists hD a s f).1; e c u

end KeyMoves
