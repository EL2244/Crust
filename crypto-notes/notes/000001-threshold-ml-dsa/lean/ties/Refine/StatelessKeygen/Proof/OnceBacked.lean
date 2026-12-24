import Refine.StatelessKeygen.Proof.OnceBase
/-! # A mark and commits are written only on signatures that hold -/
noncomputable section
namespace Refine.StatelessKeygen.Once
open Common Rust Classical
open nunatak_stateless (Abort)

variable (E : Setting)
def New (p q : Party) : Prop := q.disk.named = p.disk.named ∧
  (∀ m ∈ q.disk.mark, m ∈ p.disk.mark ∨ E.Certifies p.disk.named (E.lambda m.1) m.2.2) ∧
  ∀ m ∈ q.disk.commits, m ∈ p.disk.commits ∨ E.Enough 3 "commit" (E.lambda m.1) m.2.2
variable {E}
theorem New.same {p q : Party} (n : q.disk.named = p.disk.named) (m : q.disk.mark = p.disk.mark)
    (c : q.disk.commits = p.disk.commits) : New E p q := ⟨n, fun _ h => .inl (m ▸ h), fun _ h => .inl (c ▸ h)⟩
theorem New.trans {p q r : Party} (a : New E p q) (b : New E q r) : New E p r :=
  ⟨b.1.trans a.1, fun m h => (b.2.1 m h).elim (a.2.1 m) fun g => .inr (a.1 ▸ g), fun m h => (b.2.2 m h).elim (a.2.2 m) .inr⟩
theorem New.commits {p q : Party} {x} (n : q.disk.named = p.disk.named) (m : q.disk.mark = p.disk.mark)
    (c : q.disk.commits = p.disk.commits.or (some x)) (h : E.Enough 3 "commit" (E.lambda x.1) x.2.2) : New E p q :=
  ⟨n, fun _ g => .inl (m ▸ g), fun y g => by
    rw [c] at g
    cases e : p.disk.commits <;> rw [e] at g
    · cases g; exact .inr h
    · exact .inl g⟩
theorem New.onView {p : Party} {f : View → Out Reply} (h : ∀ v, New E p (f v).2) : New E p (E.onView p f).2 := by
  unfold Setting.onView
  split
  · split_ifs
    exacts [.same rfl rfl rfl, h _]
  · exact .same rfl rfl rfl
theorem New.ending (p : Party) (f r s) : New E p (E.ending p f r s).2 := by
  unfold Setting.ending
  dsimp only
  split_ifs
  · exact .same rfl rfl rfl
  · split <;> exact .same rfl rfl rfl
theorem New.step (p : Party) (s : Step) : New E p (E.step p s).2 := by
  cases s with
  | start | tags | marks => exact .same rfl rfl rfl
  | hellos hs =>
    simp only [Setting.step, Setting.onHellos]
    split_ifs
    · refine fold_rel (fun a b : List Hello × Party => New E a.2 b.2) (fun _ => .same rfl rfl rfl) (fun _ _ _ => New.trans) _
        (fun y h => ?_) hs ([], p)
      split_ifs
      · cases e : E.serve y.2 h
        · exact .same rfl rfl rfl
        · rw [serve_same E e]; exact .same rfl rfl rfl
      · exact .same rfl rfl rfl
    · exact .same rfl rfl rfl
  | list =>
    simp only [Setting.step, Setting.onList]
    split_ifs
    any_goals exact .same rfl rfl rfl
    split <;> exact .same rfl rfl rfl
  | forward =>
    simp only [Setting.step, Setting.onForward]
    split_ifs
    any_goals exact .same rfl rfl rfl
    split
    · exact .same rfl rfl rfl
    · rename_i q e
      rw [serve_same E e]; exact .same rfl rfl rfl
  | commit c o ws =>
    refine .onView fun v => ?_
    dsimp only
    by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
    · rw [if_pos c1]; exact .same rfl rfl rfl
    rw [if_neg c1]
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2]; exact .same rfl rfl rfl
    rw [if_neg c2]
    refine ⟨rfl, fun m h => ?_, fun _ h => .inl h⟩
    change m ∈ p.disk.mark.or _ at h
    cases e : p.disk.mark <;> rw [e] at h
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inr (by_contra fun n => c1 (.inr ⟨x, hx, n⟩))
    · exact .inl h
  | prove o ws =>
    refine .onView fun v => ?_
    dsimp only
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c]; exact .same rfl rfl rfl
    · rw [if_neg c]; exact .same rfl rfl rfl
  | ends =>
    refine .onView fun v => ?_
    dsimp only
    split_ifs
    any_goals exact .same rfl rfl rfl
    split <;> exact .same rfl rfl rfl
  | signProof => exact .onView fun _ => .same rfl rfl rfl
  | cubes =>
    refine .onView fun v => ?_
    dsimp only
    split_ifs with c1 c2
    · exact .same rfl rfl rfl
    · exact .commits rfl rfl rfl (by_contra fun n => c1 (.inl n))
    · exact .same rfl rfl rfl
  | key =>
    refine .onView fun v => ?_
    dsimp only
    split_ifs
    · exact .same rfl rfl rfl
    · split <;> exact .same rfl rfl rfl
  | final =>
    refine .onView fun v => ?_
    split_ifs
    · exact .same rfl rfl rfl
    · split
      exacts [.same rfl rfl rfl, .ending ..]
  | repair =>
    simp only [Setting.step, Setting.onRepair]
    split_ifs with c1 c2 c3 c4
    any_goals exact .same rfl rfl rfl
    split
    · exact .same rfl rfl rfl
    · exact .same rfl rfl rfl
    · refine New.trans ?_ (.ending _ _ _ _)
      exact New.commits rfl rfl rfl c4.1
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split <;> exact .same rfl rfl rfl
theorem New.steps : ∀ (l : List Step) (p : Party), New E p (E.steps p l).2
  | [], _ => .same rfl rfl rfl
  | [s], p => .step p s
  | s :: t :: l, p => by
    have h := New.step (E := E) p s
    rw [Setting.steps]
    · split
      · rename_i r q e
        rw [e] at h
        split_ifs
        exacts [h.trans (steps (t :: l) q), h]
      · exact h
    · nofun
theorem New.answer (p : Party) (x : Bytes) : New E p (E.answer p x).2 := by
  unfold Setting.answer
  split
  · exact .same rfl rfl rfl
  · rename_i rq _
    cases rq
    · exact .step ..
    · refine .onView fun v => ?_
      split
      · exact .same rfl rfl rfl
      · split_ifs
        exacts [.step .., .same rfl rfl rfl]
    · exact .steps ..

end Refine.StatelessKeygen.Once
