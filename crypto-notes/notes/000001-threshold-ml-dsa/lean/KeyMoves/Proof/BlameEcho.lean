import KeyMoves.Proof.BlameShare

/-! # The echo of the long opening -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem ends_echo (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {th γ rows c}
    (next : z.Ends D C A S q' (z.atPass D C A y b th γ rows c) fun _ => z.AtPass D C A S y b th γ rows c) :
    z.Ends D C A S (q + q') (z.atEcho D C A y b th γ rows c) fun _ => z.AtEcho D C A S y b th γ rows c := by
  let v (j : Role) := (z.ring D).spread (z.K.f + 1) (c.headD 0) j.index
  let G (j : Role) (s : State T) := ∀ l ∈ y.olds, j ≠ l → ((y.leaf l j).tagKey, D.H (.tag 8 j l th (y.leaf j l).ct (.vec (v j)))) ∈ s.logs.tags
  let Q (w : Stage T X) (j : Role) (x : T.V) := x = v j ∧ z.Has D S y j (fun r => r.step = 9 ∧ r.th = th ∧ r.opening = v j) w.2.1 ∧ G j w.2.1
  refine Move.Ends.le (q := 0 + (q + q')) (Move.Ends.round hA (.doAll fun _ => rfl) (fun _ _ _ => rfl) (Mid := fun r _ w => z.Base D C A S y w ∧
    z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1 ∧ ∀ j ∈ y.olds, z.good j = true →
      (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ x, sentBy r j = some [ofVec x] ∧ Q w j x)
    (fun t w r w₁ w₂ h e₁ e₂ _ => ?_) fun r s m => .stopIf (fun _ _ ⟨⟨a, _, c⟩, _⟩ => ⟨a, fair_vector c fun _ _ _ _ h => decide_eq_true h.1⟩) fun all => ?_) (by omega)
  · obtain ⟨a₁, -, -, a₂, a₃⟩ := h.round hD.names e₁ e₂ (roles_nodup ..) (fun _ h => (mem_olds.1 h).2) (fun _ => ⟨rfl, rfl, fun _ _ e => e⟩)
      (F := z.Heard D y 7 th y.olds fun i l => .vec ((z.ring D).spread (z.K.f + 1) (poly c ((z.ring D).pt i.index)) l.index)) (G := G)
      (Q := fun j o r => o = [ofVec (v j)] ∧ r.step = 9 ∧ r.th = th ∧ r.opening = v j) (fun j a g _ => h.runs j a g) h.heard
      (fun _ _ c h => h.before c) (fun j s s' c g l a n => c.tags (g l a n)) fun j hj g k s r heard live plays ⟨st, th', val⟩ => by
        obtain ⟨L, hL⟩ := (z.ring D).spread_linear (z.K.f + 1) j.index
        have lin (x : T.A) : poly (c.map ((z.ring D).spread (z.K.f + 1) · j.index)) x = (z.ring D).spread (z.K.f + 1) (poly c x) j.index := by
          simp only [hL]; exact poly_map L c x
        have zero : (c.map ((z.ring D).spread (z.K.f + 1) · j.index)).headD 0 = v j := by
          have := lin 0; rwa [poly_at_zero, poly_at_zero] at this
        have len : (c.map ((z.ring D).spread (z.K.f + 1) · j.index)).length = z.K.f + 1 := by rw [List.length_map, h.len]
        have own : poly (c.map ((z.ring D).spread (z.K.f + 1) · j.index)) ((D.at (z.invite.owner j)).pt r.me.index) =
          (D.at (z.invite.owner j)).spread (z.K.f + 1) (r.point - r.mask.1) r.me.index := by rw [h.ring (mem_olds.1 hj).2 g, plays.me, lin, val]
        have hears : ∀ l ∈ r.others, r.Hears D s 7 l (.vec (poly (c.map ((z.ring D).spread (z.K.f + 1) · j.index)) ((D.at (z.invite.owner j)).pt l.index))) :=
          fun l hl => by
            obtain ⟨a, b⟩ := List.mem_filter.1 (plays.rows.2.2 ▸ hl)
            rw [h.ring (mem_olds.1 hj).2 g, lin]
            exact h.hears plays (th' ▸ heard) hj g a (mem_olds.1 a).2 (by simpa using b)
        simp only [step, echoShare, live.rows st plays.rows.1, pure_bind]
        rw [guard_pass ⟨len, own, hears⟩]
        exact passes rfl (.echoShare st plays.rows.1 len own hears) putRun_run ⟨by rw [zero], rfl, th', zero⟩ (by
          rw [zero]; exact fun l a n => by simpa only [th'] using h.sends plays (e := fun _ => .vec (v j)) l a n)
    exact ⟨a₁, fun j hj g => (h.news j hj g).lasts (a₂ j (mem_news.1 hj).2 (fun c => by simpa [(mem_news.1 hj).1] using (mem_olds.1 c).1) g),
      fun j hj g => (a₃ j hj g).imp (fun c => ⟨c.1, c.2.2⟩) fun ⟨o, u, ⟨r, live, plays, o', rest⟩, v⟩ => ⟨_, o' ▸ u, rfl, ⟨r, live, plays, rest⟩, v⟩⟩
  have own {w j} (c : ∀ j ∈ y.olds, z.good j = true → (sentBy r j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ∃ x, sentBy r j = some [ofVec x] ∧ Q w j x)
      (hj : j ∈ y.olds) (g : z.good j = true) : Q w j (v j) := by
    obtain ⟨_ | _, j⟩ := j
    swap; · cases (mem_olds.1 hj).1
    obtain ⟨x, e, -⟩ := vector_of all (mem_S.2 (mem_olds.1 hj).2)
    obtain ⟨a, -⟩ | ⟨x, -, b⟩ := c _ hj g
    · simp only [Move.vector, good_old.1 g, if_true, old, a] at e; cases e
    · exact ⟨rfl, b.2⟩
  exact .blame hD.names (s := s) (m := m) (n := 8) (th := th) (from_ := y.olds) (e := fun i _ => .vec (v i))
    (fun l i hi => by simp only [decide_eq_true_eq, mem_olds, hi, and_true, v]) (fun _ h => (mem_olds.1 h).2) (fun t w ⟨⟨a, _, h⟩, e⟩ => ⟨a, (congrArg State.logs e :), fun j hj g => (own h hj g).2.1.waits fun _ h => .inr (.inr (.inr h.1)),
      fun j hj g => (own h hj g).2.2⟩) (next.imp fun t w ⟨⟨⟨a, news, h⟩, _⟩, e⟩ => ⟨a, news, fun j hj g => (own h hj g).2.1, e⟩)

end KeyMoves
