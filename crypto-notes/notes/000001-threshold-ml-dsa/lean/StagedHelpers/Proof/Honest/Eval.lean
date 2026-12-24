import Common.Hops.Proof.Eval
import Common.Tools.OracleTable
/-! # Code with no draw over random functions, and a player against a host with no draw

The results of code with no draw over random functions are its values on fixed functions. A player's run against a host with no draw is then a walk through states,
and `Tri` states what a part of the walk gives. -/
noncomputable section
namespace StagedHelpers.Honest
open Classical Finset Function Common Common.Hop
variable {Z Q α β σ ι : Type} {V : Z → Type} {R : Q → Type}

theorem eval_mem_run (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (T : Tab V)
    (hT : ∀ z v, T z = some v → v = g z) : ∃ T', (eval g p, T') ∈ (lawWith (ro ν) p T).support := by
  induction p generalizing T with
  | ret a => exact ⟨T, by simp [lawWith]⟩
  | draw p k ih =>
    obtain ⟨T', h⟩ := ih p.support_nonempty.some T hT
    exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨_, p.support_nonempty.some_mem, h⟩⟩
  | ask z k ih =>
    rcases e : T z with _ | v
    · obtain ⟨T', h⟩ := ih (g z) (update T z (some (g z))) fun y v hy => by
        by_cases c : y = z
        · subst c; simpa using hy.symm
        · exact hT y v (by rwa [update_of_ne c] at hy)
      refine ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨(g z, update T z (some (g z))), ?_, h⟩⟩
      rw [ro_none ν e, PMF.mem_support_map_iff]
      exact ⟨g z, hg z, rfl⟩
    · obtain rfl := hT z v e
      obtain ⟨T', h⟩ := ih (g z) T hT
      refine ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨(g z, T), ?_, h⟩⟩
      rw [ro_some ν e, PMF.mem_support_pure_iff]
/-- The value on any functions that the distributions allow can occur. -/
theorem eval_mem (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) :
    eval g p ∈ ((Env.random ν).law p).support := by
  obtain ⟨T, h⟩ := eval_mem_run ν g hg p (fun _ => none) (by simp)
  exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => none, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩⟩
theorem run_eq_eval (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (hp : NoDraw p) (T : Tab V) (r : α × Tab V) (hr : r ∈ (lawWith (ro ν) p T).support) :
    (∀ z v, T z = some v → r.2 z = some v) ∧ ∀ g : (z : Z) → V z, (∀ z v, r.2 z = some v → v = g z) → r.1 = eval g p := by
  induction p generalizing T with
  | ret a =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | draw p k ih => exact hp.elim
  | ask z k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, e'⟩ := mem_ro ν hy
    obtain ⟨h1, h2⟩ := ih y.1 (hp _) y.2 hr
    have hz : r.2 z = some y.1 := h1 z _ (by rw [e, update_self])
    refine ⟨fun w v hw => ?_, fun g hg => ?_⟩
    · by_cases c : w = z
      · subst c; rw [hz, e' v hw]
      · exact h1 w v (by rw [e, update_of_ne c, hw])
    · rw [h2 g hg, hg z _ hz]; rfl
/-- Each result of code with no draw is its value on some functions. -/
theorem exists_eval (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (hp : NoDraw p) {y : α} (hy : y ∈ ((Env.random ν).law p).support) :
    ∃ g : (z : Z) → V z, y = eval g p := by
  obtain ⟨T, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨fun z => (r.2 z).getD (ν z).support_nonempty.some, (run_eq_eval ν hp T r hr).2 _ fun z v e => by rw [e]; rfl⟩

theorem eval_mapM (g : (z : Z) → V z) (l : List ι) (f : ι → Prog Z V α) : eval g (l.mapM f) = l.map fun i => eval g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, eval_pure, ih, List.map_cons]
theorem eval_ite (g : (z : Z) → V z) (c : Prop) [Decidable c] (p p' : Prog Z V α) : eval g (if c then p else p') = if c then eval g p else eval g p' :=
  apply_ite ..
theorem noDraw_mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_ite {c : Prop} {_ : Decidable c} {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') : NoDraw (if c then p else p') := by
  split_ifs <;> assumption
theorem via_mapM (h : (x : Q) → Prog Z V (R x)) (l : List ι) (f : ι → Prog Q R α) : (l.mapM f).via h = l.mapM fun i => (f i).via h := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]

/-! ## A walk through states -/
variable (step : (x : Q) → σ → R x × σ)
/-- The result and the last state of a player whose moves are answered by `step`. -/
def go : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw p k, s => go (k p.support_nonempty.some) s
  | .ask x k, s => go (k (step x s).1) (step x s).2
theorem eval_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    eval g (p.serve h s) = go (fun x s => eval g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih _ s
  | ask x k ih => exact (eval_bind g (h x s) _).trans (ih _ _)
theorem go_pure (a : α) (s : σ) : go step (pure a) s = (a, s) := rfl
theorem go_call (x : Q) (s : σ) : go step (call x) s = step x s := rfl
theorem go_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) : go step (p >>= f) s = go step (f (go step p s).1) (go step p s).2 := by
  show go step (p.bind f) s = _
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih _ s
  | ask x k ih => exact ih _ _
theorem go_map (f : α → β) (p : Prog Q R α) (s : σ) : go step (f <$> p) s = (f (go step p s).1, (go step p s).2) := go_bind step p _ s
/-- Code whose calls leave the state as it is. -/
theorem go_via (g : (z : Z) → V z) {look : (z : Z) → Prog Q R (V z)} (h : ∀ z s, go step (look z) s = (g z, s)) (p : Prog Z V α) (s : σ) :
    go step (p.via look) s = (eval g p, s) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact (go_bind step (look z) _ s).trans (by rw [h]; exact ih _)
theorem go_each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (h : ∀ i s, go step (f i) s = (v i, s)) (s : σ) : go step (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ n ih =>
    simp only [each, go_bind, h, go_pure, ih (f := fun i => f i.succ) (v := fun i => v i.succ) fun i => h i.succ]
    exact Prod.ext (Fin.cons_self_tail v) rfl

/-- From a state that meets `P`, the result and the last state meet `P'`. -/
def Tri (P : σ → Prop) (p : Prog Q R α) (P' : α → σ → Prop) : Prop := ∀ s, P s → P' (go step p s).1 (go step p s).2
variable {step} {P P₁ : σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {P₂ : β → σ → Prop}
theorem Tri.skip (h : Tri step P p fun _ => P₁) (h' : ∀ a, Tri step P₁ (f a) P₂) : Tri step P (p >>= f) P₂ :=
  fun s hs => by rw [go_bind]; exact h' _ _ (h s hs)
theorem Tri.value {v : α} (h : Tri step P p fun a s => a = v ∧ P₁ s) (h' : Tri step P₁ (f v) P₂) : Tri step P (p >>= f) P₂ :=
  fun s hs => by rw [go_bind, (h s hs).1]; exact h' _ (h s hs).2
theorem Tri.still {v : α} (h : ∀ s, go step p s = (v, s)) (h' : Tri step P (f v) P₂) : Tri step P (p >>= f) P₂ :=
  fun s hs => by rw [go_bind, h]; exact h' _ hs
theorem Tri.mono {P' P'' : α → σ → Prop} (h : Tri step P p P') (h₁ : ∀ s, P₁ s → P s) (h₂ : ∀ a s, P' a s → P'' a s) : Tri step P₁ p P'' :=
  fun s hs => h₂ _ _ (h s (h₁ s hs))
theorem Tri.list [DecidableEq ι] {S : Finset ι} {f : ι → Prog Q R α} {v : ι → α} {I : Finset ι → σ → Prop}
    (h : ∀ D ⊆ S, ∀ j ∈ S, j ∉ D → Tri step (I D) (f j) fun a s => a = v j ∧ I (insert j D) s) (l : List ι) (hl : l.Nodup) (D : Finset ι)
    (hD : D ⊆ S) (hS : ∀ j ∈ l, j ∈ S ∧ j ∉ D) : Tri step (I D) (l.mapM f) fun a s => a = l.map v ∧ I (D ∪ l.toFinset) s := by
  induction l generalizing D with
  | nil => exact fun s hs => ⟨rfl, by rw [List.toFinset_nil, union_empty]; exact hs⟩
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := hS j (by simp)
    rw [List.mapM_cons]
    refine (h D hD j h1 h2).value ((ih hl (insert j D) (insert_subset h1 hD) fun i hi => ⟨(hS i (by simp [hi])).1, ?_⟩).value fun s hs => ⟨rfl, ?_⟩)
    · rw [mem_insert, not_or]
      exact ⟨fun e => hj (e ▸ hi), (hS i (by simp [hi])).2⟩
    · rwa [List.toFinset_cons, union_insert, ← insert_union]
/-- A loop over a finite set, with an invariant on the members that have had their turn. -/
theorem Tri.loop [DecidableEq ι] {S : Finset ι} {f : ι → Prog Q R α} {v : ι → α} (I : Finset ι → σ → Prop)
    (h : ∀ D ⊆ S, ∀ j ∈ S, j ∉ D → Tri step (I D) (f j) fun a s => a = v j ∧ I (insert j D) s) :
    Tri step (I ∅) (S.toList.mapM f) fun a s => a = S.toList.map v ∧ I S s := by
  simpa using Tri.list h S.toList S.nodup_toList ∅ (empty_subset _) (by simp)
/-- A loop over the numbers below `n`. -/
theorem Tri.each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (I : ℕ → σ → Prop)
    (h : ∀ i : Fin n, Tri step (I i) (f i) fun a s => a = v i ∧ I (i + 1) s) : Tri step (I 0) (each n f) fun a s => a = v ∧ I n s := by
  induction n generalizing I with
  | zero => exact fun s hs => ⟨funext fun i => i.elim0, hs⟩
  | succ n ih =>
    exact (h 0).value ((ih (v := fun i => v i.succ) (fun k => I (k + 1)) fun i => h i.succ).value fun s hs => ⟨Fin.cons_self_tail v, hs⟩)

end StagedHelpers.Honest
