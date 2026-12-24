import KeyMoves.Proof.BlameStore

/-! # The offset passes, and the old places confirm -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem ends_store (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {th γ rows c} :
    z.Ends D C A S q (z.atStore D C A y b th γ rows c) fun _ => z.AtStore D C A S y b th γ rows (c.headD 0) := by
  have hH := hD.names
  refine Acted.shows (Acted.le (q := 0 + (q + 0)) (.bind (.doAll fun _ => rfl) fun _ => ?_) (by omega)) fun t w r w' _ h e _ => ?_
  · simp only [Move.turn, bind_assoc, pure_bind]
    exact Acted.bind (.gap hA) fun _ => Acted.now (fun _ => rfl) fun _ => Acted.memory fun _ => Acted.bind (q := 0) (q' := 0) (.doAll fun _ => rfl) fun _ => .pure _
  obtain ⟨r₂, w₂, e₂, e⟩ := e.bind
  obtain ⟨b₁, -, b₃, -, b₅⟩ := e₂.doAllIf (S := S) hH h.reached h.apart (roles_nodup ..) (fun j hj => (mem_olds.1 hj).2) (fun _ => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun j => z.Has D S y j fun r => r.step = 10 ∧ r.th = th ∧ r.offset = c.headD 0)
    (Q := fun i _ s => ∀ l ∈ roles ∅ y.S', ((y.leaf l i).tagKey, D.H (.tag 10 i l th (y.leaf i l).ct (.vec (c.headD 0)))) ∈ s.logs.tags)
    (fun j a g _ => h.runs j a g) (fun j s s' k a => a.kept k)
    (fun j _ s s' k a l hl => k.tags (a l hl)) fun j hj g k s tr trace ⟨r, alive, plays, st, th', val⟩ => by
      obtain live | ⟨no, dead⟩ := alive
      swap; · exact ⟨(absurd · no), fun _ _ e => let ⟨_, l⟩ := (Can.did e.can).touched ⟨rfl, rfl⟩ rfl; (dead.not_live l).elim⟩
      simp only [step, confirm, live.rows st plays.rows.1, pure_bind]
      refine ⟨fun _ => .pure _, fun _ _ e l hl => ?_⟩
      cases e
      obtain ⟨new, c⟩ := mem_news.1 hl
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, plays.tags c (h.peer c (fun e => by simpa [← e, new] using (mem_olds.1 hj).1) (.inr (mem_olds.1 hj).1))
        (List.mem_map.2 ⟨l, plays.rows.2.1 ▸ hl, rfl⟩), by rw [th', val]⟩)
  obtain ⟨u, w₃, e₃, e⟩ := e.bind
  obtain ⟨_, w₄, g₃, e₄⟩ := e₃.bind
  obtain ⟨rfl, rfl⟩ := e₄.now.memory.pure
  obtain ⟨r₃, w₅, e₅, e⟩ := e.bind
  obtain ⟨rfl, rfl⟩ := e.pure
  obtain ⟨c₁, c₂⟩ := g₃.gapMay hH b₁ h.steady
  refine (h.still c₁ (b₃.none.still.trans c₂.none)).stores hH e₅ (th := th) (fun j hj g => ?_) fun p timely l hl =>
    ⟨fun i hi => ?_, fun i hi => ⟨(mem_filter.1 hi).1, Talk.valid_tagged (mem_filter.1 hi).2⟩⟩
  · obtain ⟨new, c⟩ := mem_news.1 hj
    have v := b₃.kept j (h.invited j c) g
    rw [if_pos ⟨c, fun e => by simpa [new] using (mem_olds.1 e.1).1⟩] at v
    exact (h.news j hj g).lasts (v.lasts.trans (c₂.lasts j (h.invited j c) g))
  · have c := h.goes p timely (good_old.2 hi)
    obtain ⟨_, _, h⟩ := (b₅ _ (mem_olds.2 ⟨rfl, c⟩) (good_old.2 hi)).resolve_left fun u => let ⟨x, j, e⟩ := u.2.2 p; nomatch e.symm.trans (timely x j)
    exact mem_filter.2 ⟨mem_S.2 c, (Talk.valid_good (good_old.2 hi)).2 (c₂.tags (h l hl))⟩

theorem ends_pass (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {th γ rows c}
    (next : z.Ends D C A S q' (z.atStore D C A y b th γ rows c) fun _ => z.AtStore D C A S y b th γ rows (c.headD 0)) :
    z.Ends D C A S (q + q') (z.atPass D C A y b th γ rows c) fun _ => z.AtPass D C A S y b th γ rows c := by
  have hH := hD.names
  refine Move.Ends.le (Enacts.bind (q' := q + q') (Mid := fun _ _ => True) ((Acted.doAll fun _ => rfl).shows (Post := fun _ r w => (z.Base D C A S y w ∧
    Just S A z.good y.cast (refused r)) ∧ (refused r = [] → z.AtStore D C A S y b th γ rows (c.headD 0) w)) fun t w r w₁ _ h e₁ _ => ?_) (fun _ _ _ _ _ => trivial)
    fun r => Move.Ends.stopIf (fun _ _ a => a.1) fun no => ?_) (by omega)
  swap
  · simp only [Move.turn, bind_assoc, pure_bind]
    refine Enacts.bind (Mid := fun _ _ => True) ((Acted.gap hA).shows (Post := fun _ _ => z.AtStore D C A S y b th γ rows (c.headD 0)) fun t w _ w' _ a e _ => ?_)
      (fun _ _ _ _ _ => trivial) fun _ => .now (fun _ _ => rfl) fun _ => .memory fun _ => next.mono le_rfl (fun _ _ => trivial) (fun _ _ _ a => a) fun _ _ _ a => a
    replace a := a.2 no
    obtain ⟨u, v⟩ := e.gapMay hH a.reached a.steady
    exact ⟨a.still u v, fun j hj g => (a.news j hj g).lasts (v.lasts j (a.invited j (mem_news.1 hj).2) g),
      fun j hj g => (a.runs j hj g).lasts (v.lasts j (a.invited j (mem_olds.1 hj).2) g)⟩
  have olds (j) (hj : j ∈ y.olds) := (mem_olds.1 hj).2
  obtain ⟨a₁, -, a₃, a₄, a₅⟩ := e₁.doAllIf (S := S) hH h.reached h.apart (roles_nodup ..) olds (fun _ => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun j s => z.Heard D y 8 th y.olds (fun i _ => .vec ((z.ring D).spread (z.K.f + 1) (c.headD 0) i.index)) s ∧
      z.Has D S y j (fun r => r.step = 9 ∧ r.th = th ∧ r.opening = (z.ring D).spread (z.K.f + 1) (c.headD 0) j.index) s)
    (Q := fun j _ => z.Has D S y j fun r => r.step = 10 ∧ r.th = th ∧ r.offset = c.headD 0) (fun j a g _ => ⟨h.heard, h.runs j a g⟩)
    (fun j s s' k a => ⟨a.1.before k.toBefore, a.2.kept k⟩) (fun j _ s s' k a => a.kept k) fun j hj g k s tr trace ⟨heard, r, alive, plays, st, th', val⟩ => by
      obtain live | ⟨no, dead⟩ := alive
      swap; · exact ⟨(absurd · no), fun _ _ e => let ⟨_, l⟩ := (Can.did e.can).touched ⟨rfl, rfl⟩ rfl; (dead.not_live l).elim⟩
      have ring := h.ring (olds j hj) g
      have own : poly (List.ofFn ((z.ring D).cut (z.K.f + 1) (c.headD 0))) ((D.at (z.invite.owner j)).pt r.me.index) = r.opening := by
        rw [ring, plays.me, val, Rings.spread_eq]
      have hears : ∀ l ∈ r.others, r.Hears D s 8 l (.vec (poly (List.ofFn ((z.ring D).cut (z.K.f + 1) (c.headD 0))) ((D.at (z.invite.owner j)).pt l.index))) :=
        fun l hl => by
          obtain ⟨a, b⟩ := List.mem_filter.1 (plays.rows.2.2 ▸ hl)
          rw [ring, ← Rings.spread_eq]
          exact h.hears plays (th' ▸ heard) hj g a (mem_olds.1 a).2 (by simpa using b)
      simp only [step, passOffset, live.rows st plays.rows.1, pure_bind]
      rw [guard_pass ⟨List.length_ofFn, own, hears⟩]
      refine ⟨fun _ => .pure _, fun _ _ e => ?_⟩
      cases e
      refine ⟨_, .inl ⟨let ⟨K, i, a⟩ := live.sits; ⟨K, i, a.named, by simp [a.gone], by simp [a.seat]⟩, putRun_run⟩,
        plays.next (n := y.num j) (.passOffset st plays.rows.1 List.length_ofFn own hears), rfl, th', ?_⟩
      refine Eq.trans ?_ ((hD.rings z.K.setting.profile).parts (z.K.f + 1) (by omega) (c.headD 0))
      rw [ring]
      exact congrArg _ (funext fun y => by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos y.2]; rfl)
  refine ⟨⟨h.calm a₁ a₃, a₄.mono olds⟩, fun no => ⟨h.calm a₁ a₃, fun j hj g => ?_, fun j hj g => ?_⟩⟩
  · obtain ⟨new, c⟩ := mem_news.1 hj
    have u := a₃.kept j (h.invited j c) g
    rw [if_pos ⟨c, fun e => by simpa [new] using (mem_olds.1 e.1).1⟩] at u
    exact (h.news j hj g).kept u
  · exact let ⟨_, _, h⟩ := (a₅ j hj g).resolve_left fun c => List.not_mem_nil (no ▸ c.2.1); h

end KeyMoves
