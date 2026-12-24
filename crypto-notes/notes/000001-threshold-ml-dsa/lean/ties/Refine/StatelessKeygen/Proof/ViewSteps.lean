import Refine.StatelessKeygen.Statement.View
/-! # How cubes and the share of t enter a view, and the steps of an answer -/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

/-- The two clauses on the outcome y of the step s on p. -/
def Enters (p : Party) (s : Step) (y : Out Reply) : Prop := ∀ w ∈ y.2.view,
  (w.cubes ≠ [] → ∃ v ∈ p.view, Shares v w ∧ (w.cubes = v.cubes ∨ ∃ c e r, s = .cubes c e ∧ y.1 = .ok r)) ∧
  (w.t ≠ [] → ∃ v ∈ p.view, Shares v w ∧ (w.t = v.t ∧ w.o₃ = v.o₃ ∨ ∃ o m r, s = .key o m ∧ y.1 = .ok r))
namespace Enters
variable {E : Setting} {p : Party} {s : Step}
theorem keep {y : Out Reply} {v w : View} (a : p.view = some v) (b : y.2.view = some w) (h : Shares v w)
    (c : w.cubes = v.cubes) (t : w.t = v.t) (o : w.o₃ = v.o₃) : Enters p s y := fun x hx => by
  cases b.symm.trans hx
  exact ⟨fun _ => ⟨v, a, h, .inl c⟩, fun _ => ⟨v, a, h, .inl ⟨t, o⟩⟩⟩
theorem same {y : Out Reply} (h : y.2.view = p.view) : Enters p s y := fun w hw =>
  keep (h ▸ hw) hw ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl w hw
theorem blank {y : Out Reply} {w : View} (b : y.2.view = some w) (c : w.cubes = []) (t : w.t = []) : Enters p s y :=
  fun x hx => by
    cases b.symm.trans hx
    exact ⟨fun n => absurd c n, fun n => absurd t n⟩
theorem onView {f : View → Out Reply} (g : ∀ v, p.view = some v → Enters p s (f v)) : Enters p s (E.onView p f) := by
  unfold Setting.onView
  split
  · split_ifs
    exacts [same rfl, g _ ‹_›]
  · exact same rfl
theorem serve {q : Party} {x : Hello} (e : E.serve p x = some q) : q.view = p.view := by
  unfold Setting.serve at e
  split_ifs at e <;> cases e <;> rfl
theorem ending (q : Party) (f r s) : (E.ending q f r s).2.view = q.view := by
  unfold Setting.ending
  dsimp only
  split_ifs
  · rfl
  · split <;> rfl
theorem step (s : Step) : Enters p s (E.step p s) := by
  cases s with
  | start | tags | marks => exact same rfl
  | hellos hs =>
    simp only [Setting.step, Setting.onHellos]
    split_ifs
    · refine same (List.foldlRecOn (motive := fun y : List Hello × Party => y.2.view = p.view) hs _ rfl fun y g x _ => ?_)
      split_ifs
      · cases e : E.serve y.2 x
        exacts [g, (serve e).trans g]
      · exact g
    · exact same rfl
  | list L d f ws =>
    simp only [Setting.step, Setting.onList]
    split_ifs
    any_goals exact same rfl
    split
    · exact same rfl
    · generalize e : Option.filter _ _ = o
      cases o with
      | none => exact blank rfl rfl rfl
      | some v => exact keep (Option.filter_eq_some_iff.1 e).1 rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  | forward =>
    simp only [Setting.step, Setting.onForward]
    split_ifs
    any_goals exact same rfl
    split
    · exact same rfl
    · exact same (serve ‹_›)
  | commit c o ws =>
    refine onView fun v hv => ?_
    dsimp only
    by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
    · rw [if_pos c1]; exact same rfl
    rw [if_neg c1]
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2]; exact same rfl
    rw [if_neg c2]
    by_cases e : v.o₁ = some o
    · rw [if_pos e]; exact keep hv rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    · rw [if_neg e]; exact blank rfl rfl rfl
  | prove o ws =>
    refine onView fun v hv => ?_
    dsimp only
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c]; exact same rfl
    rw [if_neg c]
    by_cases e : v.o₂ = o
    · subst e; rw [if_pos rfl]; exact keep hv rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    · rw [if_neg e]; exact blank rfl rfl rfl
  | ends =>
    refine onView fun v hv => ?_
    dsimp only
    split_ifs
    any_goals exact same rfl
    split
    exacts [same rfl, keep hv rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl]
  | signProof => exact onView fun _ _ => same rfl
  | cubes c e =>
    refine onView fun v hv => ?_
    dsimp only
    split_ifs
    any_goals exact same rfl
    rintro _ ⟨⟩
    exact ⟨fun _ => ⟨v, hv, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl⟩⟩, fun _ => ⟨v, hv, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩⟩
  | key =>
    refine onView fun v hv => ?_
    dsimp only
    split_ifs
    · exact same rfl
    · split
      · exact same rfl
      · rintro _ ⟨⟩
        exact ⟨fun _ => ⟨v, hv, ⟨rfl, rfl, rfl, rfl⟩, .inl rfl⟩, fun _ => ⟨v, hv, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl⟩⟩⟩
  | final =>
    refine onView fun v hv => ?_
    split_ifs
    · exact same rfl
    · split
      exacts [same rfl, same (ending ..)]
  | repair =>
    simp only [Setting.step, Setting.onRepair]
    split_ifs
    any_goals exact same rfl
    split
    exacts [same rfl, same rfl, same (ending ..)]
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split <;> exact same rfl
theorem steps : ∀ (l : List Step) (p : Party), ∃ k, k <+: l ∧ (E.steps p l).2 = k.foldl (fun q s => (E.step q s).2) p
  | [], _ => ⟨[], List.nil_prefix, rfl⟩
  | [s], _ => ⟨[s], List.prefix_rfl, rfl⟩
  | s :: t :: l, p => by
    have one : [s] <+: s :: t :: l := ⟨t :: l, rfl⟩
    rw [Setting.steps]
    · split
      · rename_i r q e
        split_ifs
        · obtain ⟨k, hk, g⟩ := steps (t :: l) q
          exact ⟨s :: k, List.cons_prefix_cons.2 ⟨rfl, hk⟩, by rw [List.foldl_cons, e]; exact g⟩
        · exact ⟨[s], one, by rw [List.foldl_cons, e]; rfl⟩
      · exact ⟨[s], one, rfl⟩
    · nofun
theorem runs (p : Party) (x : Bytes) : ∃ l, l <+: ((Request.read x).elim [] Request.stepList) ∧
    (E.answer p x).2 = l.foldl (fun q s => (E.step q s).2) p := by
  unfold Setting.answer
  cases Request.read x with
  | none => exact ⟨[], List.nil_prefix, rfl⟩
  | some rq =>
    cases rq with
    | one s => exact ⟨[s], List.prefix_rfl, rfl⟩
    | whole l => exact steps l p
    | on U s =>
      simp only [Setting.request, Setting.onView]
      split
      · split_ifs
        · exact ⟨[], List.nil_prefix, rfl⟩
        · split
          · exact ⟨[], List.nil_prefix, rfl⟩
          · split_ifs
            exacts [⟨[s], List.prefix_rfl, rfl⟩, ⟨[], List.nil_prefix, rfl⟩]
      · exact ⟨[], List.nil_prefix, rfl⟩
theorem finish (p : Party) (x : Bytes) : (E.finish p x).2.view = p.view := by
  unfold Setting.finish
  split
  · rfl
  · dsimp only
    split_ifs <;> rfl
  · rfl
theorem named (p : Party) (x : Bytes) : (E.nameCoordinator p x).2.view = p.view := by
  unfold Setting.nameCoordinator
  split_ifs <;> rfl

end Enters
end Refine.StatelessKeygen
