import RobustTables.Proof.Batches.Leaves.SaltedFixed

/-! # Salted leaves: the early host and the host that hides salts agree until a logged salt is true -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical OnFixed
open MoulinCores (coupled_maps)
open scoped ENNReal
namespace Swapping
variable {I S M A D Z : Type} {V : Z → Type} (g : (c : Z ⊕ I) → Two V (fun _ => S) c) (val : I → A → M)

/-- The leaf was taken. -/
def Done (y : Phase A) : Prop := y = .taken ∨ ∃ a, y = .rooted a
/-- The early table holds each leaf at its true point. At a point with another salt, or on an index that was sent, it holds what the late host would answer. The late
host has not read a point with a true salt that was not sent. -/
structure Rel (G : I → Phase A) (e e' : Store I S M D) (K : Set I) : Prop where
  set : e.set = fun _ => none
  sent : ∀ i ∈ K, G i = .taken
  noted : ∀ i a, G i = .noted a ∨ G i = .rooted a → e.formed i = (saltAt g i, val i a)
  taken : ∀ i, G i = .taken → e.formed i = (saltAt g i, (e'.formed i).2)
  leaf : ∀ i, Done (G i) → e.table (i, e.formed i) = some (e'.leaf i)
  shown : ∀ z, z.1 ∈ K ∨ z.2.1 ≠ saltAt g z.1 → e.table z = (e'.set z).or (e'.table z)
  shut : ∀ z, z.1 ∉ K → z.2.1 = saltAt g z.1 → e'.table z = none ∧ e'.set z = none ∧ (e.table z ≠ none → Done (G z.1) ∧ z.2 = e.formed z.1)
variable {g val} {G : I → Phase A} {e e' : Store I S M D} {K : Set I}

theorem Rel.ask (h : Rel g val G e e' K) {z : I × S × M} (o : z.1 ∈ K ∨ z.2.1 ≠ saltAt g z.1) (s : e'.set z = none) (t : e.table z = none) (d : D) :
    Rel g val G { e with table := update e.table z (some d) } { e' with table := update e'.table z (some d) } K := by
  refine ⟨h.set, h.sent, h.noted, h.taken, fun i c => ?_, fun y c => ?_, fun y c c' => ?_⟩
  · have := h.leaf i c
    exact (update_of_ne (fun n => by rw [n, t] at this; cases this) _ _).trans this
  · by_cases n : y = z
    · subst n; simp only [update_self, s, Option.none_or]
    · simp only [update_of_ne n]; exact h.shown y c
  · have n : y ≠ z := fun n => by subst n; exact o.elim c fun o => o c'
    simp only [update_of_ne n]; exact h.shut y c c'
theorem Rel.note (h : Rel g val G e e' K) {i : I} (m : G i = .fresh) (a : A) : Rel g val (update G i (.noted a)) (formAt g val e i a) e' K := by
  have nd : ¬ Done (G i) := by rw [m]; rintro (c | ⟨_, c⟩) <;> cases c
  refine ⟨h.set, fun j c => ?_, fun j b c => ?_, fun j c => ?_, fun j c => ?_, h.shown, fun y c c' => ?_⟩
  · have := h.sent j c
    rwa [update_of_ne fun n => by rw [n, m] at this; cases this]
  · by_cases n : j = i
    · subst n
      rw [update_self] at c
      rcases c with c | c <;> cases c
      simp only [formAt, update_self]
    · simp only [formAt, update_of_ne n] at c ⊢; exact h.noted j b c
  · by_cases n : j = i
    · subst n; rw [update_self] at c; cases c
    · simp only [formAt, update_of_ne n] at c ⊢; exact h.taken j c
  · by_cases n : j = i
    · subst n; rw [update_self] at c; rcases c with c | ⟨_, c⟩ <;> cases c
    · simp only [formAt, update_of_ne n] at c ⊢; exact h.leaf j c
  · obtain ⟨x₁, x₂, x₃⟩ := h.shut y c c'
    refine ⟨x₁, x₂, fun t => ?_⟩
    have n : y.1 ≠ i := fun n => nd (n ▸ (x₃ t).1)
    simp only [formAt, update_of_ne n]; exact x₃ t
theorem Rel.unread (h : Rel g val G e e' K) {i : I} {a : A} (m : G i = .noted a) : e.table (i, e.formed i) = none := by
  have k : i ∉ K := fun c => by have := h.sent i c; rw [m] at this; cases this
  by_contra t
  have := ((h.shut (i, e.formed i) k (by rw [h.noted i a (.inl m)])).2.2 t).1
  rw [m] at this; rcases this with c | ⟨_, c⟩ <;> cases c
theorem Rel.root (h : Rel g val G e e' K) {i : I} {a : A} (m : G i = .noted a) (d : D) : Rel g val (update G i (G i).root)
    { e with table := update e.table (i, e.formed i) (some d) } { e' with leaf := update e'.leaf i d } K := by
  have k : i ∉ K := fun c => by have := h.sent i c; rw [m] at this; cases this
  have f := h.noted i a (.inl m)
  rw [m, Phase.root]
  refine ⟨h.set, fun j c => ?_, fun j b c => ?_, fun j c => ?_, fun j c => ?_, fun y c => ?_, fun y c c' => ?_⟩
  · rw [update_of_ne fun n : j = i => k (n ▸ c)]; exact h.sent j c
  · by_cases n : j = i
    · subst n
      rw [update_self] at c
      rcases c with c | c <;> cases c
      exact f
    · rw [update_of_ne n] at c; exact h.noted j b c
  · by_cases n : j = i
    · subst n; rw [update_self] at c; cases c
    · rw [update_of_ne n] at c; exact h.taken j c
  · by_cases n : j = i
    · subst n; simp only [update_self]
    · rw [update_of_ne n] at c
      simp only [update_of_ne n]
      exact (update_of_ne (fun x => n (congrArg Prod.fst x)) _ _).trans (h.leaf j c)
  · refine (update_of_ne (fun n => ?_) _ _).trans (h.shown y c)
    subst n
    exact c.elim k fun c => c (by rw [f])
  · obtain ⟨x₁, x₂, x₃⟩ := h.shut y c c'
    refine ⟨x₁, x₂, fun t => ?_⟩
    by_cases n : y = (i, e.formed i)
    · subst n; exact ⟨by rw [update_self]; exact .inr ⟨a, rfl⟩, rfl⟩
    · have := x₃ (by simpa only [update_of_ne n] using t)
      have n' : y.1 ≠ i := fun x => n (Prod.ext x (x ▸ this.2))
      rw [update_of_ne n']; exact this
theorem Rel.take (h : Rel g val G e e' K) {i : I} {a : A} (m : G i = .rooted a) :
    Rel g val (update G i .taken) e { e' with formed := update e'.formed i ((e'.formed i).1, val i a) } K := by
  have done (j) : Done (update G i .taken j) ↔ Done (G j) := by
    by_cases n : j = i
    · subst n; rw [update_self]; exact ⟨fun _ => .inr ⟨a, m⟩, fun _ => .inl rfl⟩
    · rw [update_of_ne n]
  refine ⟨h.set, fun j c => ?_, fun j b c => ?_, fun j c => ?_, fun j c => h.leaf j ((done j).1 c), h.shown, fun y c c' => ?_⟩
  · by_cases n : j = i
    · subst n; exact update_self ..
    · rw [update_of_ne n]; exact h.sent j c
  · by_cases n : j = i
    · subst n; rw [update_self] at c; rcases c with c | c <;> cases c
    · rw [update_of_ne n] at c; exact h.noted j b c
  · by_cases n : j = i
    · subst n; simp only [update_self]; exact h.noted j a (.inr m)
    · rw [update_of_ne n] at c; simp only [update_of_ne n]; exact h.taken j c
  · rw [done]; exact h.shut y c c'
theorem Rel.send (h : Rel g val G e e' K) {i : I} (m : G i = .taken) :
    Rel g val G e { e' with set := update e'.set (i, saltAt g i, (e'.formed i).2) (some (e'.leaf i)) } (insert i K) := by
  rw [← h.taken i m]
  refine ⟨h.set, fun j c => ?_, h.noted, h.taken, h.leaf, fun y c => ?_, fun y c c' => ?_⟩
  · rcases c with rfl | c; exacts [m, h.sent j c]
  · by_cases n : y = (i, e.formed i)
    · subst n; simp only [update_self, Option.some_or]; exact h.leaf i (.inl m)
    · simp only [update_of_ne n]
      by_cases o : y.1 ∈ K ∨ y.2.1 ≠ saltAt g y.1
      · exact h.shown y o
      · obtain ⟨o, o'⟩ := not_or.1 o
        obtain ⟨x₁, x₂, x₃⟩ := h.shut y o (not_not.1 o')
        have a : y.1 = i := (c.resolve_right o').resolve_right o
        rw [x₁, x₂, Option.none_or]
        by_contra t
        exact n (Prod.ext a (a ▸ (x₃ t).2))
  · have n : y ≠ (i, e.formed i) := fun n => c (.inl (congrArg Prod.fst n))
    simp only [update_of_ne n]; exact h.shut y (fun k => c (.inr k)) c'

variable [Fintype D] [Nonempty D] (g val)
theorem look_none {z : I × S × M} (t : e.table z = none) : lookAt e z = (unif D).map fun d => (d, { e with table := update e.table z (some d) }) := by
  rw [lookAt, ro_none _ t, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun d => ?_)
  simp only [comp_apply]; congr; exact Subsingleton.elim _ _
theorem step (x : Op I S M A ⊕ Z) (G : I → Phase A) (e : Store I S M D) (u : Store I S M D × Set I × List (I × S)) (m : May x G) (h : Rel g val G e u.1 u.2.1) :
    Coupled (fun r r' => Bad g r'.2.2.2 ∨ r.1 = r'.1 ∧ Rel g val (next x G) r.2 r'.2.1 r'.2.2.1) 1 0 (hostAt g val false x e) (hiddenAt g val x u) := by
  obtain ⟨e', K, l⟩ := u
  dsimp only at h
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [hiddenAt, hostAt, h.set, Option.elim]
    by_cases o : z.1 ∈ K ∨ z.2.1 ≠ saltAt g z.1
    · have t := h.shown z o
      rcases s : e'.set z with _ | d
      · rw [s, Option.none_or] at t
        rcases t' : e'.table z with _ | d
        · rw [t'] at t
          simp only [look_none t, look_none t', PMF.map_comp]
          exact coupled_maps _ fun d _ => .inr ⟨rfl, h.ask o s t d⟩
        · rw [t'] at t
          simp only [lookAt, ro_some _ t, ro_some _ t', PMF.pure_map]
          exact Coupled.pure (.inr ⟨rfl, h⟩)
      · rw [s, Option.some_or] at t
        simp only [lookAt, ro_some _ t, PMF.pure_map]
        exact Coupled.pure (.inr ⟨rfl, h⟩)
    · obtain ⟨o, o'⟩ := not_or.1 o
      rw [(h.shut z o (not_not.1 o')).2.1]
      refine Coupled.of_forall _ fun r hr _ => .inl ?_
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨(z.1, z.2.1), by simp only [if_neg o, List.mem_cons, true_or], (not_not.1 o').symm⟩
  · exact Coupled.pure (.inr ⟨rfl, h.note m a⟩)
  · obtain ⟨a, m⟩ := m
    simp only [hiddenAt, hostAt, Bool.false_eq_true, if_false, look_none (h.unread m)]
    exact coupled_maps _ fun d _ => .inr ⟨rfl, h.root m d⟩
  · exact Coupled.pure (.inr ⟨rfl, h.take m⟩)
  · exact Coupled.pure (.inr ⟨h.taken i m, h.send m⟩)
  · exact Coupled.pure (.inr ⟨rfl, h⟩)
theorem stays (x : Op I S M A ⊕ Z) (u : Store I S M D × Set I × List (I × S)) (b : Bad g u.2.2) : ∀ r ∈ (hiddenAt g val x u).support, Bad g r.2.2.2 := by
  obtain ⟨e', K, l⟩ := u
  intro r hr
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [hiddenAt] at hr
    rcases s : e'.set z with _ | d
    · rw [s] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨γ, c, t⟩ := b
      refine ⟨γ, ?_, t⟩
      dsimp only at c ⊢
      split_ifs; exacts [c, List.mem_cons_of_mem _ c]
    · rw [s] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact b
  case inl.leaf => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact b
  all_goals cases (PMF.mem_support_pure_iff _ _).1 hr; exact b
end Swapping

theorem swap : Swap := by
  intro I S M A D Z V _ _ _ _ _ ν code e q plain h₁ h₂ o g
  obtain ⟨val, h⟩ := gives_exists g plain
  rw [fixed_second h, fixed_onCells h, mean_map]
  refine Orderly.run (Rel := fun G e u => Swapping.Rel g val G e u.1 u.2.1) (Bad := fun u => Bad g u.2.2) (Swapping.step g val) (Swapping.stays g val) o
    (s := e) (t := (e, ∅, [])) ⟨h₁, nofun, ?_, nofun, ?_, fun z _ => ?_, fun z _ _ => ?_⟩
  · rintro i a (c | c) <;> cases c
  · rintro i (c | ⟨_, c⟩) <;> cases c
  · simp only [h₁, h₂, Option.none_or]
  · simp only [h₁, h₂, ne_eq, not_true, false_imp_iff, and_self]

end RobustTables.Batch.Leaves
