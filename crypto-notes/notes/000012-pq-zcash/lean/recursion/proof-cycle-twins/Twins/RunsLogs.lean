import Twins.TwinDefinitions
/-! Runs, logs: elementary facts. -/
open Classical
namespace LazyTwins
variable {C V α β : Type} {B B' : C → Option V}
@[simp] theorem run_ret (a : α) : run B (.ret a) = some a := rfl
@[simp] theorem run_fail : run B (.fail : Prog C V α) = none := rfl
@[simp] theorem run_call (c) (k : V → Prog C V α) : run B (.call c k) = (B c).bind fun v => run B (k v) := rfl
@[simp] theorem run_bind (P : Prog C V α) (f : α → Prog C V β) :
    run B (P.bind f) = (run B P).bind fun a => run B (f a) := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | call c k ih => simp only [Prog.bind, run_call, ih, Option.bind_assoc]
theorem run_bind_some {P : Prog C V α} {f : α → Prog C V β} {b} :
    run B (P.bind f) = some b ↔ ∃ a, run B P = some a ∧ run B (f a) = some b := by
  rw [run_bind, Option.bind_eq_some_iff]
@[simp] theorem run_test {p : Prop} {x} : run B (test p) = some x ↔ p := by
  unfold test; split_ifs with h <;> simp [h]
@[simp] theorem run_each {f : α → Prog C V Unit} {l x} :
    run B (each f l) = some x ↔ ∀ a ∈ l, run B (f a) = some () := by
  induction l with
  | nil => simp [each]
  | cons a l ih => simp only [each, run_bind_some, ih, List.forall_mem_cons]
                   exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, b⟩⟩
theorem run_mono (h : ∀ c v, B c = some v → B' c = some v) {P : Prog C V α} {a} (e : run B P = some a) :
    run B' P = some a := by
  induction P with
  | ret a => exact e
  | fail => exact e
  | call c k ih =>
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    simp [h c v h1, ih v h2]

variable {D D' : Log C V} {c x : C} {v : V} {ev : Log C V → C → V → Prop}
theorem get_mem (h : get D c = some v) : (c, v) ∈ D := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    unfold get at h; split_ifs at h with e
    · cases h; cases e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem get_none (h : get D c = none) (v) : (c, v) ∉ D := by
  induction D with
  | nil => simp
  | cons p D ih =>
    unfold get at h; split_ifs at h with e
    intro m; rcases List.mem_cons.1 m with m | m
    · exact e (by rw [← m])
    · exact ih h m
theorem Free.tail {p} (h : Free ev (p :: D)) : Free ev D := h.2.2
theorem Free.suffix (h : Free ev D') (s : D <:+ D') : Free ev D := by
  obtain ⟨E, rfl⟩ := s
  induction E with
  | nil => exact h
  | cons p E ih => exact ih h.tail
theorem Free.mono {ev' : Log C V → C → V → Prop} (i : ∀ D c v, ev' D c v → ev D c v) (h : Free ev D) :
    Free ev' D := by
  induction D with
  | nil => trivial
  | cons p D ih => exact ⟨h.1, fun e => h.2.1 (i _ _ _ e), ih h.2.2⟩
theorem Free.get (h : Free ev D) (m : (c, v) ∈ D) : get D c = some v := by
  induction D with
  | nil => cases m
  | cons p D ih =>
    rcases List.mem_cons.1 m with m | m
    · subst m; simp [LazyTwins.get]
    · have : p.1 ≠ c := fun e => get_none h.1 v (e ▸ m)
      simp [LazyTwins.get, this, ih h.2.2 m]
theorem Free.get_mono (h : Free ev D') (s : D <:+ D') (c v) (e : LazyTwins.get D c = some v) : LazyTwins.get D' c = some v :=
  h.get (s.subset (get_mem e))
theorem older_suffix (D : Log C V) (x) : older D x <:+ D := by
  induction D with
  | nil => exact List.suffix_rfl
  | cons p D ih =>
    unfold older; split_ifs
    · exact List.suffix_cons _ _
    · exact ih.trans (List.suffix_cons _ _)
theorem older_cons (h : get D c = some v) : (c, v) :: older D c <:+ D := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    unfold get at h; unfold older; split_ifs at h ⊢ with e
    · cases h; cases e; exact List.suffix_rfl
    · exact (ih h).trans (List.suffix_cons _ _)
theorem Free.older_eq (h : Free ev D') (s : D <:+ D') (m : (c, v) ∈ D) : older D' c = older D c := by
  obtain ⟨E, rfl⟩ := s
  induction E with
  | nil => rfl
  | cons p E ih =>
    have : p.1 ≠ c := fun e => get_none h.1 v (e ▸ List.mem_append_right _ m)
    simp only [List.cons_append, older, this, ite_false]
    exact ih h.tail
/-- no event at the first call of a logged cell -/
theorem Free.at (h : Free ev D) (m : (c, v) ∈ D) : ¬ ev (older D c) c v :=
  (h.suffix (older_cons (h.get m))).2.1
/-- two logged cells are equal, or one is older -/
theorem Free.tri (h : Free ev D) {p q : C × V} (a : p ∈ D) (b : q ∈ D) :
    p = q ∨ p ∈ older D q.1 ∨ q ∈ older D p.1 := by
  rcases List.suffix_or_suffix_of_suffix (older_cons (h.get (c := p.1) (v := p.2) a))
    (older_cons (h.get (c := q.1) (v := q.2) b)) with s | s
  · rcases List.mem_cons.1 (s.subset List.mem_cons_self) with e | e
    exacts [.inl e, .inr (.inl e)]
  · rcases List.mem_cons.1 (s.subset List.mem_cons_self) with e | e
    exacts [.inl e.symm, .inr (.inr e)]
theorem Free.time_lt (h : Free ev D) (m : (c, v) ∈ older D x) : (older D c).length < (older D x).length := by
  rw [h.older_eq (older_suffix D x) m]
  exact (older_cons ((h.suffix (older_suffix D x)).get m)).length_le
end LazyTwins
