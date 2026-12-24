import Refine.StatelessKeygen.Proof.ViewSteps
/-! # Each step keeps a view coherent -/
noncomputable section
namespace Refine.StatelessKeygen.Views
open Common Rust Classical
open nunatak_stateless (Abort)

variable {E : Setting}
theorem same {p q : Party} (h : OneAt E p) (v : q.view = p.view) (m : q.disk.me = p.disk.me) : OneAt E q := by
  unfold OneAt; rw [v, m]; exact h
theorem put {p q : Party} {v : View} (h : Coherent E p.disk.me v) (e : q.view = some v) (m : q.disk.me = p.disk.me) :
    OneAt E q := fun w hw => by
  cases e.symm.trans hw
  exact m ▸ h
theorem empty {j : ℕ} {v : View} (a : v.proof = none) (b : v.ends = []) (c : v.cubes = []) (d : v.t = []) : Coherent E j v :=
  ⟨fun _ h => by simp [a] at h, fun h => absurd b h, fun h => absurd c h, fun h => absurd d h⟩
theorem onView {p : Party} {f : View → Out Reply} (h : OneAt E p) (g : ∀ v, Coherent E p.disk.me v → OneAt E (f v).2) :
    OneAt E (E.onView p f).2 := by
  unfold Setting.onView
  split
  · split_ifs
    exacts [h, g _ (h _ ‹_›)]
  · exact h
theorem opened {C : Calls} {j pair kd0 s U own other tags o} (h : C.opening j pair kd0 s U own other tags = .ok o) :
    other.1 ≠ j ∧ (2 ≤ (others j j).countP fun i => ∃ key ∈ pair i,
      C.openMac key kd0 s U i j (line j own other.1 other.2 (point i)) = tags[i]!) ∧ o = line j own other.1 other.2 0 := by
  unfold Calls.opening at h
  split_ifs at h with a b
  cases h
  exact ⟨fun e => a (.inl e), not_lt.1 b, rfl⟩
theorem bound {α β : Type} {x : Except Abort α} {f : α → Except Abort β} {b : β} (h : x >>= f = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem serve {p q : Party} {x : Hello} (h : OneAt E p) (e : E.serve p x = some q) : OneAt E q := by
  unfold Setting.serve at e
  split_ifs at e <;> cases e <;> exact same h rfl rfl
theorem ending {p : Party} (h : OneAt E p) (f r s) : OneAt E (E.ending p f r s).2 := by
  unfold Setting.ending
  dsimp only
  split_ifs
  · exact h
  · split
    exacts [h, same h rfl rfl]

theorem withCubes {j : ℕ} {v : View} (g : Coherent E j v) (n : v.ends ≠ []) {X : List Fq}
    (hX : X = first 5635 (fun s => (E.rounds j v 1).m s + v.o₂[s]!) ++ first 20 (E.rand (E.seeds v) j (Calls.label "rho" (E.U₀ v) 0))) :
    Coherent E j { v with cubes := X } := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (g.ends n).1
  obtain ⟨o, -, u, -⟩ := g.proof x hx
  refine ⟨g.proof, g.ends, fun _ => ⟨o, u, hX⟩, fun m => ?_⟩
  obtain ⟨r, s, y⟩ := g.t m
  have q : v.cubes = X := (g.cubes r).2.2.trans hX.symm
  exact ⟨q ▸ r, s, y⟩

variable {p : Party} (h : OneAt E p)
include h
theorem onHellos (hs) : OneAt E (E.onHellos p hs).2 := by
  unfold Setting.onHellos
  split_ifs
  · refine List.foldlRecOn (motive := fun y : List Hello × Party => OneAt E y.2) hs _ h fun y g x _ => ?_
    split_ifs
    · cases e : E.serve y.2 x
      exacts [g, serve g e]
    · exact g
  · exact h
theorem onList (L d f ws) : OneAt E (E.onList p L d f ws).2 := by
  unfold Setting.onList
  dsimp only
  split_ifs
  any_goals exact h
  split
  · exact same h rfl rfl
  · refine put (p := p) ?_ rfl rfl
    change Coherent E p.disk.me ((p.view.filter _).getD _)
    cases e : p.view.filter fun v => E.lambda v.list = E.lambda L
    · exact empty rfl rfl rfl rfl
    · exact h _ (Option.filter_eq_some_iff.1 e).1
theorem onForward (L x) : OneAt E (E.onForward p L x).2 := by
  unfold Setting.onForward
  dsimp only
  split_ifs
  any_goals exact h
  split
  · exact h
  · exact serve h ‹_›
theorem onCommit (c o ws) : OneAt E (E.onCommit p c o ws).2 := onView h fun v g => by
  dsimp only
  by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
  · rw [if_pos c1]; exact h
  rw [if_neg c1]
  by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
  · rw [if_pos c2]; exact h
  rw [if_neg c2]
  refine put (p := p) ?_ rfl rfl
  split_ifs
  exacts [g, empty rfl rfl rfl rfl]
theorem onProve (o ws) : OneAt E (E.onProve p o ws).2 := onView h fun v g => by
  dsimp only
  by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
  · rw [if_pos c]; exact h
  rw [if_neg c]
  simp only [not_or, not_not] at c
  refine put (p := p) ?_ rfl rfl
  by_cases e : v.o₂ = o
  · subst e
    rw [if_pos rfl]
    refine ⟨fun x hx => ⟨c.2.2, c.2.1, rfl, rfl, (Option.some.inj hx).symm⟩, fun n => absurd rfl n, fun n => ?_, fun n => ?_⟩
    · obtain ⟨a, -, d⟩ := g.cubes n
      exact ⟨a, rfl, d⟩
    · obtain ⟨a, b, d⟩ := g.t n
      exact ⟨a, (g.cubes a).2.1 ▸ b, d⟩
  · rw [if_neg e]
    exact ⟨fun x hx => ⟨c.2.2, c.2.1, rfl, rfl, (Option.some.inj hx).symm⟩, fun n => absurd rfl n, fun n => absurd rfl n,
      fun n => absurd rfl n⟩
theorem onEnds (l) : OneAt E (E.onEnds p l).2 := onView h fun v g => by
  dsimp only
  split_ifs with c
  · exact h
  · split
    · exact h
    rename_i e he
    obtain ⟨own, ho, hp, hx⟩ := c
    have z : (provers v.ws).zip (l.map (·.2.1)) = l.map fun x => (x.1, x.2.1) := by rw [← hp, List.zip_map']
    refine put (p := p) ?_ rfl rfl
    refine ⟨g.proof, fun _ => ⟨Option.ne_none_iff_exists'.2 ⟨own, ho⟩, ?_, ?_, e, ?_, rfl⟩, g.cubes, g.t⟩
    · change (l.map (·.2.1)).length = (provers v.ws).length
      rw [← hp]; simp
    · intro x m n
      change x ∈ (provers v.ws).zip (l.map (·.2.1)) at m
      rw [z] at m
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      exact (hx y hy n).trans (g.proof own ho).2.2.2.2
    · change ((provers v.ws).zip (l.map (·.2.1))).mapM _ = _
      rw [z, List.mapM_map]; exact he
  · exact h
theorem onCubes (c e) : OneAt E (E.onCubes p c e).2 := onView h fun v g => by
  dsimp only
  split_ifs with c1 c2
  · exact h
  · refine put (p := p) ?_ rfl rfl
    exact withCubes g (fun n => c1 (.inr n)) rfl
  · exact h
theorem onKey (o t) : OneAt E (E.onKey p o t).2 := onView h fun v g => by
  dsimp only
  split_ifs with c
  · exact h
  · split
    · exact h
    rename_i o₃ t' e
    obtain ⟨a, ea, e⟩ := bound e
    obtain ⟨f, ef, e⟩ := bound e
    obtain ⟨b, eb, e⟩ := bound e
    cases e
    refine put (p := p) ?_ rfl rfl
    exact ⟨g.proof, g.ends, g.cubes, fun _ => ⟨c, rfl, f, ef, eb⟩⟩
theorem onFinal (o t) : OneAt E (E.onFinal p o t).2 := onView h fun v _ => by
  split_ifs
  · exact h
  · split
    exacts [h, ending h _ _ _]
theorem onRepair (L d f r s c) : OneAt E (E.onRepair p L d f r s c).2 := by
  unfold Setting.onRepair
  dsimp only
  split_ifs
  any_goals exact h
  split
  · exact same h rfl rfl
  · exact same h rfl rfl
  · refine ending ?_ _ _ _
    exact same h rfl rfl
theorem step (s : Step) : OneAt E (E.step p s).2 := by
  cases s
  case pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split
    exacts [same h rfl rfl, h]
  case signProof => exact onView h fun _ _ => h
  exacts [h, onHellos h _, onList h _ _ _ _, onForward h _ _, onCommit h _ _ _, onProve h _ _, onEnds h _, onCubes h _ _,
    onKey h _ _, onFinal h _ _, h, onRepair h _ _ _ _ _ _, h]
omit h in
theorem steps : ∀ (l : List Step) {p : Party}, OneAt E p → OneAt E (E.steps p l).2
  | [], _, h => h
  | [s], _, h => step h s
  | s :: t :: l, p, h => by
    have g := step h s
    rw [Setting.steps]
    · split
      · rename_i r q e
        rw [e] at g
        split_ifs
        exacts [steps (t :: l) g, g]
      · exact g
    · nofun
theorem answer (x) : OneAt E (E.answer p x).2 := by
  unfold Setting.answer
  split
  · exact h
  · rename_i rq _
    cases rq
    · exact step h _
    · refine onView h fun v _ => ?_
      split
      · exact h
      · split_ifs
        exacts [step h _, h]
    · exact steps _ h
theorem finish (x) : OneAt E (E.finish p x).2 := by
  unfold Setting.finish
  split
  · exact h
  · dsimp only
    split_ifs <;> exact same h rfl rfl
  · exact h
theorem named (x) : OneAt E (E.nameCoordinator p x).2 := by
  unfold Setting.nameCoordinator
  split_ifs <;> exact same h rfl rfl
omit h
theorem on_view {C : Calls} {j u sk d p} (e : C.on j u sk d = .ok p) : p.view = none := by
  unfold Calls.on at e
  split_ifs at e
  cases e; rfl

end Views

open Views in
theorem oneView_holds : OneView where
  starts C j u sk d x p m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m
    · exact on_view m.symm
    · unfold Calls.redraw at m
      split_ifs at m
      exact on_view m.symm
    · obtain ⟨_, -, e⟩ := bound m.symm
      exact on_view e
    · obtain ⟨_, -, e⟩ := bound m.symm
      obtain ⟨q, eq, e⟩ := bound e
      have n := on_view eq
      split_ifs at e
      split at e
      · split at e
        · split_ifs at e
          cases e; exact n
        · cases e
      · cases e; exact n
  keeps _ _ x h := ⟨step h, answer h x, finish h x, named h x⟩
  runs _ p x := ⟨Enters.runs p x, Enters.finish p x, Enters.named p x⟩
  cubes _ _ s w hw := (Enters.step s w hw).1
  t _ _ s w hw := (Enters.step s w hw).2
  key E p other tags r p' e := by
    simp only [Setting.step, Setting.onKey, Setting.onView] at e
    split at e
    swap; · cases e
    rename_i v hv
    split_ifs at e with c1 c2
    · cases e
    · cases e
    split at e
    · cases e
    rename_i o₃ t g
    cases e
    obtain ⟨a, ea, g⟩ := bound g
    obtain ⟨_, -, g⟩ := bound g
    obtain ⟨_, -, g⟩ := bound g
    cases g
    obtain ⟨n, m, l⟩ := opened ea
    exact ⟨v, hv, c2, ⟨n, m⟩, _, rfl, l, _, rfl⟩
  final E p other tags r p' e := by
    simp only [Setting.step, Setting.onFinal, Setting.onView] at e
    split at e
    swap; · cases e
    rename_i v hv
    split_ifs at e with c1 c2
    · cases e
    · cases e
    split at e
    · cases e
    rename_i f rs g
    obtain ⟨a, ea, g⟩ := bound g
    obtain ⟨f', ef, g⟩ := bound g
    cases g
    obtain ⟨n, m, rfl⟩ := opened ea
    refine ⟨v, hv, c2, ⟨n, m⟩, f, ?_, ef⟩
    unfold Setting.ending at e
    dsimp only at e
    split_ifs at e
    · cases e
    · split at e <;> cases e
      rfl

end Refine.StatelessKeygen
