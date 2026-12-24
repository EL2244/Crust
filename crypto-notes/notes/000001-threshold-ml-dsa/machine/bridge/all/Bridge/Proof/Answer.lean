import Bridge.Proof.Step
/-! How the common game answers a step of a party. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Function Classical
open Common.Threshold (Command Note Log Config Event Model Move Goal onOracles)
variable {Ξ σ : Type} {m₀ : Machine XQ σ} {m : Ξ → Machine XQ σ} {W : Moulin.Num → Com} {verify : Bytes → Bytes → Bytes → Orc (Option Bool)}
variable {g : Config (scheme m₀ m W verify)} {t : Track m₀ m W verify} {w : World σ} {i : Id} {run : ℕ} {x : Input Ξ}

theorem Good.effected (h : Good g t w) (hm : Family m₀ m) (f : Fits (plain W) i run x) (al : (model m₀ m W verify).allows g.log i run x)
    (new : x.isLeft → ∀ c, ¬ g.log.Started i run c) {r r' : Ans × World σ}
    (e : Effect (m (move x).2) i (move x).1 (((t.procs i (handle run (move x).1)).map (·.1)).getD t.count)
      ((g.state i).world i g.shared (handle run (move x).1)) w r r') :
    r'.2.flag = true ∨ let t' := t.after i (handle run (move x).1) (move x) (events r.1)
      (t'.procs i (handle run (move x).1)).map (·.2) = r.2.procs.getLast?.map (fun p => (p.task.e, m₀.view p.store)) ∧
      Good (after g i run x r.1 r.2) { t' with log := (after g i run x r.1 r.2).log } r'.2 := by
  have near := h.near f new
  obtain ⟨a, u'⟩ := r; obtain ⟨a', w'⟩ := r'
  obtain ⟨l, rfl, -, e | ⟨rfl, rfl, rfl⟩ | ⟨ne, d⟩⟩ := e
  · exact .inl e
  · refine .inr (h.stepped f al new ⟨[], rfl, rfl⟩ rfl nofun near.ek (fun _ _ => rfl) h.keys' near.secret (fun _ _ => rfl) (.inl ⟨rfl, ?_, ?_, rfl⟩))
    · simp only [Party.world]; cases (g.state i).procs _ <;> rfl
    · simp [Track.after, events, stored]
  have ne' : l.map (see (m (move x).2)) ≠ [] := by simpa using ne
  have p := d.procs
  have sh := h.shown i (handle run (move x).1)
  have view (s : σ) : (stored (l.map (see (m (move x).2)))).getD (m₀.view s) = m₀.view ((stored l).getD s) := by
    rw [stored_see, (hm _).1]; cases stored l <;> rfl
  have none' (k : ¬ isCall (move x).1) : (g.state i).procs (handle run (move x).1) = none ∧ t.procs i (handle run (move x).1) = none := by
    have : (g.state i).procs (handle run (move x).1) = none := by simpa [Party.world] using near.other k
    exact ⟨this, by simpa [this] using sh⟩
  refine .inr (h.stepped f al new d.files d.begun d.only d.ek ?_ ?_ d.secret d.others ?_)
  · intro j hj
    generalize (move x).1 = c at p
    cases c <;> rw [p.1]
    exact update_of_ne hj ..
  · simp only [Track.after, events, ne', if_false]
    generalize (move x).1 = c at p
    cases c <;> rw [p.1, ← h.keys']
  · have fc := fits_call f
    simp only [Moved, Track.after, events, ne', if_false]
    generalize hc : (move x).1 = c at *
    cases c
    case start q e d a b inp co =>
      obtain ⟨-, q, p1, p2, p3, p4, p5, p6, p7⟩ := p
      rcases fc with ⟨-, ⟨c, k⟩, k'⟩ | ⟨_, _, _, _, k, -⟩
      · exact .inr ⟨q, t.count, by dsimp only at p1; simp [p1], by simp [view, p4, p7], .inl ⟨c, co, k, k', rfl, p5, rfl, rfl, p2, p3, p6⟩⟩
      · cases k
    case call n e a b =>
      obtain ⟨-, q, q', p1, p2, p3, p4, p5, p6, p7⟩ := p
      cases k : t.procs i (handle run (.call n e a b)) with
      | none => simp [k, h.count] at p1
      | some y =>
        simp only [k, Option.map_some, Option.getD_some] at p1 p3 sh
        have z := (h.place _ _ _ k).symm.trans p1
        rw [z] at sh
        refine .inr ⟨q', y.1, by dsimp only at p2; simp [p2], ?_, .inr ⟨y, q, rfl, rfl, z, rfl, p3, p4, p5, p6⟩⟩
        have := Option.some.inj sh
        simp [this, view, p5, p7]
    all_goals
      obtain ⟨z, z'⟩ := none' id
      exact .inl ⟨p.2.2, by rw [p.2.1, z]; rfl, by simp only [z', Option.map_none]; rw [← z', update_eq_self, update_eq_self], rfl⟩

section
variable {Q Q' α β γ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_eq (p : Common.Prog Q R α) (k : α → Common.Prog Q R β) : (p >>= k) = p.bind k := rfl
theorem assoc (p : Common.Prog Q R α) (k : α → Common.Prog Q R β) (k' : β → Common.Prog Q R γ) :
    (p.bind k).bind k' = p.bind fun a => (k a).bind k' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask q k ih => exact congrArg _ (funext ih)
theorem serve_bind (h : (x : Q) → τ → Common.Prog Q' R' (R x × τ)) (p : Common.Prog Q R α) (k : α → Common.Prog Q R β) (s : τ) :
    (p.bind k).serve h s = (p.serve h s).bind fun r => (k r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext (ih · s))
  | ask q k ih => exact (congrArg (h q s).bind (funext fun r => ih r.1 r.2)).trans (assoc ..).symm
end
theorem serve_onOracles {α : Type} (bad) (T : Common.Prog XQ (fun _ => E2E.Y) α) (z : Board) :
    (onOracles T).serve ((scheme m₀ m W verify).link bad i) z = T.bind fun a => .ret (a, z) := by
  induction T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask q k ih => exact congrArg _ (funext ih)
theorem answer_step (k : ¬ g.log.Corrupt i ∧ (model m₀ m W verify).allows g.log i run x ∧ (x.isLeft → ∀ c, ¬ g.log.Started i run c))
    (f : Fits (plain W) i run x) : (model m₀ m W verify).answer (.step i run x) g = .draw (.pure ()) fun _ =>
      (up (step (m (move x).2) (plain W) ((g.state i).world i g.shared (handle run (move x).1)) (aimed 0 (move x).1))).bind fun
        | none => .ret (some (.seen [], []), ⟨g.log.add (.step i run x (.seen []) []), update g.state i (g.state i), g.shared⟩)
        | some r => .ret (some (r.1, notes (r.2.procs.getLast?.map fun p => (p.task.e, m₀.view p.store))), after g i run x r.1 r.2) := by
  have b (a z) : (board a).serve ((scheme m₀ m W verify).link g.log.Corrupt i) z = .ret (z.serve g.log.Corrupt (some i) a) := rfl
  simp only [Model.answer, if_pos k, Party.act, if_pos f, bind_eq, serve_bind, b, serve_onOracles]
  refine congrArg _ (funext fun _ => ?_)
  simp only [Common.Prog.bind, assoc, Board.serve, k.1, Option.mem_def, Option.some.injEq, exists_eq_left', not_false_eq_true, if_true]
  rw [serve_onOracles, assoc]
  refine congrArg _ (funext fun r => ?_)
  rcases r with _ | ⟨a, u⟩
  · show Common.Prog.ret _ = Common.Prog.ret _; congr; exact Subsingleton.elim ..
  · simp only [Common.Prog.bind, serve_bind, b, Board.serve, k.1, if_false]
    show Common.Prog.ret _ = Common.Prog.ret _; unfold after; congr; exact Subsingleton.elim ..

end Bridge
