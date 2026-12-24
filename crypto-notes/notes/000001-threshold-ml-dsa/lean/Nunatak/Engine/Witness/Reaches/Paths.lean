import Nunatak.Engine.Proof.Delivers.Eval
/-! # Paths of positive chance

A *path* of a program fixes a value of positive chance at each draw, and answers each call by a fixed function. A path under
fixed functions is also one under random oracles, which can take the same values, and a result on a path has positive chance. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Function Common Nunatak.Engine.Delivery

section Path
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} (o : (x : Q) → R x)
/-- Some draws of positive chance lead to a result that meets `P`, when `o` answers the calls. -/
def Path (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∃ b ∈ l.support, Path P (k b)
  | .ask x k => Path P (k (o x))
/-- Whatever the program draws, its result meets `P`, when `o` answers the calls. -/
def All (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, All P (k b)
  | .ask x k => All P (k (o x))

theorem path_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    Path o P (p >>= f) ↔ Path o (fun a => Path o P (f a)) p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact exists_congr fun b => and_congr_right fun _ => ih b
  | ask x k ih => exact ih _
theorem path_map {P : β → Prop} {p : Prog Q R α} {f : α → β} : Path o P (f <$> p) ↔ Path o (fun a => P (f a)) p :=
  path_bind o
theorem all_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    All o P (p >>= f) ↔ All o (fun a => All o P (f a)) p := by
  induction p with
  | ret b => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact ih _
theorem all_map {P : β → Prop} {p : Prog Q R α} {f : α → β} : All o P (f <$> p) ↔ All o (fun a => P (f a)) p :=
  all_bind o
theorem all_true (p : Prog Q R α) : All o (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih _
variable {o}
theorem Path.and {P P' : α → Prop} {p : Prog Q R α} (h : Path o P p) (h' : All o P' p) : Path o (fun a => P a ∧ P' a) p := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h (h' b)⟩
  | ask x k ih => exact ih _ h h'
theorem Path.mono {P P' : α → Prop} {p : Prog Q R α} (h : Path o P p) (i : ∀ a, P a → P' a) : Path o P' p := by
  induction p with
  | ret b => exact i b h
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih => exact ih _ h
theorem All.mono {P P' : α → Prop} {p : Prog Q R α} (h : All o P p) (i : ∀ a, P a → P' a) : All o P' p := by
  induction p with
  | ret b => exact i b h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ih _ h
theorem All.seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : All o P p)
    (hf : ∀ a, P a → All o P' (f a)) : All o P' (p >>= f) := (all_bind o).2 (h.mono hf)
theorem All.path {P : α → Prop} {p : Prog Q R α} (h : All o P p) : Path o P p := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact ⟨_, l.support_nonempty.choose_spec, ih _ (h _)⟩
  | ask x k ih => exact ih _ h
theorem all_of_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : All o P p := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ih _ (h _)
/-- A host with no draw, which answers each call `x` by `o x`, keeps the paths. -/
theorem path_via {o' : (x : Q') → R' x} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x (P : R x → Prop), Path o' P (h x) ↔ P (o x)) {P : α → Prop} {p : Prog Q R α} :
    Path o' P (p.via h) ↔ Path o P p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact exists_congr fun b => and_congr_right fun _ => ih b
  | ask x k ih => exact (path_bind o').trans ((hh x _).trans (ih _))
/-- A result on a path has positive chance. -/
theorem Path.pos {P : α → Prop} {p : Prog Q R α} (h : Path o P p) : 0 < (Env.fixed o).Pr (P <$> p) := by
  have key : ∃ a ∈ (Common.fixed o p).support, P a := by
    induction p with
    | ret a => exact ⟨a, by simp [Common.fixed], h⟩
    | draw l k ih =>
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨a, ha, e⟩ := ih b h
      exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩, e⟩
    | ask x k ih => exact ih _ h
  obtain ⟨a, ha, e⟩ := key
  rw [Env.Pr, Env.law_map, Env.law_fixed]
  exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, eq_true e⟩))
    (PMF.apply_ne_top _ _)
end Path

section Two
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (o : (z : Z') → V' z)
/-- The answers of `g` to the first family of calls and of `o` to the second. -/
def both : (x : Z ⊕ Z') → Two V V' x
  | .inl z => g z
  | .inr z => o z
variable {g o}
theorem all_of_on {P : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} (h : On o P p) : All (both g o) P p := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ih _ (h _ (by cases x <;> trivial))
/-- Random oracles can take the values of `o`, so a path under `o` is a path under them. -/
theorem path_keeps {ν : (z : Z') → PMF (V' z)} (ho : ∀ z, o z ∈ (ν z).support) {P : α → Prop}
    {p : Prog (Z ⊕ Z') (Two V V') α} (h : Path (both g o) P p) (T : (z : Z') → Option (V' z))
    (hT : ∀ z v, T z = some v → v = o z) : Path g (fun r => P r.1) (p.serve (keeps ν) T) := by
  induction p generalizing T with
  | ret a => exact h
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h T hT⟩
  | ask x k ih =>
    refine (path_bind g (p := keeps ν x T)).2 ?_
    rcases x with z | z
    · exact ih _ h T hT
    · cases e : T z with
      | some v =>
        simp only [keeps, e]
        rw [hT z v e]
        exact ih _ h T hT
      | none =>
        simp only [keeps, e]
        refine ⟨o z, ho z, ih _ h _ fun z' v e' => ?_⟩
        dsimp only at e'
        by_cases q : z' = z
        · subst q; rw [update_self] at e'; exact (Option.some.inj e').symm
        · rw [update_of_ne q] at e'; exact hT z' v e'
theorem path_aside {ν : (z : Z') → PMF (V' z)} (ho : ∀ z, o z ∈ (ν z).support) {P : α → Prop}
    {p : Prog (Z ⊕ Z') (Two V V') α} (h : Path (both g o) P p) : Path g P (aside ν p) :=
  (path_map g).2 (path_keeps ho h _ fun _ _ e => nomatch e)
/-- What holds on every path under random oracles holds under each fixed function. -/
theorem all_of_keeps {ν : (z : Z') → PMF (V' z)} {P : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α}
    {T : (z : Z') → Option (V' z)} (h : Leaves (fun r => P r.1) (p.serve (keeps ν) T)) (hT : ∀ z v, T z = some v → v = o z) :
    All (both g o) P p := by
  induction p generalizing T with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) hT
  | ask x k ih =>
    replace h := (leaves_bind (p := keeps ν x T)).1 h
    rcases x with z | z
    · exact ih _ (h (g z)) hT
    · cases e : T z with
      | some v =>
        simp only [keeps, e] at h
        rw [hT z v e] at h
        exact ih _ h hT
      | none =>
        simp only [keeps, e] at h
        refine ih _ (h (o z)) fun z' v e' => ?_
        dsimp only at e'
        by_cases q : z' = z
        · subst q; rw [update_self] at e'; exact (Option.some.inj e').symm
        · rw [update_of_ne q] at e'; exact hT z' v e'
theorem all_of_aside {ν : (z : Z') → PMF (V' z)} {P : α → Prop} {p : Prog (Z ⊕ Z') (Two V V') α} (h : Leaves P (aside ν p)) :
    All (both g o) P p := all_of_keeps (leaves_map.1 h) fun _ _ e => nomatch e
/-- A program of the first family keeps its results beside a second family. -/
theorem on_left {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    On o P (p.via fun y => call (R := Two V V') (Sum.inl y)) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v _ => ih v (h v)
end Two
end Nunatak.Engine.Reaches
