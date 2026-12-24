import Stateless.Steps.Statement.Party
import Common.Tools.Law
import Common.Tools.Prog
/-! # Programs on fixed answers

A program that draws nothing has one result on fixed answers. If this result has a property on all answers, then it has the
property with chance 1 when private random oracles answer. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common

variable {Q α β γ : Type} {R : Q → Type}

/-- The result of a program on the answers `o`, or nothing if it draws. -/
def res (o : (x : Q) → R x) : Prog Q R α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask x k => res o (k (o x))
/-- The result of a program that may refuse, or nothing if it refuses or draws. -/
def ev (o : (x : Q) → R x) (p : OptionT (Prog Q R) α) : Option α := (res o p.run).bind id

variable (o : (x : Q) → R x)
theorem res_pure (a : α) : res o (pure a : Prog Q R α) = some a := rfl
theorem res_call (x : Q) : res o (call x : Prog Q R (R x)) = some (o x) := rfl
theorem res_bind (p : Prog Q R α) (f : α → Prog Q R β) : res o (p >>= f) = (res o p).bind fun a => res o (f a) := by
  induction p with
  | ret a => rfl
  | draw l k ih => rfl
  | ask x k ih => exact ih _
theorem res_map (f : α → β) (p : Prog Q R α) : res o (f <$> p) = (res o p).map f := by
  rw [← bind_pure_comp, res_bind]; cases res o p <;> rfl
theorem res_ite (c : Prop) [Decidable c] (p p' : Prog Q R α) : res o (if c then p else p') = if c then res o p else res o p' := by
  split_ifs <;> rfl
theorem res_each {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) (e : ∀ i, res o (f i) = some (v i)) :
    res o (each n f) = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, res_bind, e 0, Option.bind_some, res_bind, ih _ (fun i => v i.succ) fun i => e i.succ]
    exact congrArg some (Fin.cons_self_tail v)
theorem res_mapM (f : α → Prog Q R β) (v : α → β) (l : List α) (e : ∀ a, res o (f a) = some (v a)) :
    res o (l.mapM f) = some (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, res_bind, e, Option.bind_some, res_bind, ih]; rfl
theorem res_foldlM (f : β → α → Prog Q R β) (v : β → α → β) (l : List α) (b : β) (e : ∀ b a, res o (f b a) = some (v b a)) :
    res o (l.foldlM f b) = some (l.foldl v b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons, res_bind, e, Option.bind_some, ih]; rfl

theorem ev_pure (a : α) : ev o (pure a : OptionT (Prog Q R) α) = some a := rfl
theorem ev_failure : ev o (failure : OptionT (Prog Q R) α) = none := rfl
theorem ev_bind (p : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) :
    ev o (p >>= f) = (ev o p).bind fun a => ev o (f a) := by
  unfold ev
  rw [OptionT.run_bind, Option.elimM, res_bind]
  rcases res o p.run with _ | _ | a <;> rfl
theorem ev_map (f : α → β) (p : OptionT (Prog Q R) α) : ev o (f <$> p) = (ev o p).map f := by
  rw [← bind_pure_comp, ev_bind]; cases ev o p <;> rfl
theorem ev_lift (p : Prog Q R α) : ev o (OptionT.lift p) = res o p := by
  unfold ev
  rw [OptionT.run_lift, res_bind]
  cases res o p <;> rfl
theorem ev_ite (c : Prop) [Decidable c] (p p' : OptionT (Prog Q R) α) :
    ev o (if c then p else p') = if c then ev o p else ev o p' := by split_ifs <;> rfl
theorem ev_need {c : Prop} (h : c) : ev o (need c) = some () := by unfold need; rw [if_pos h]; rfl
theorem ev_some' (a : α) : ev o (some' (some a)) = some a := rfl
theorem ev_each {n : ℕ} (f : Fin n → OptionT (Prog Q R) α) (v : Fin n → α) (e : ∀ i, ev o (f i) = some (v i)) :
    ev o (each n f) = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, ev_bind, e 0, Option.bind_some, ev_bind, ih _ (fun i => v i.succ) fun i => e i.succ]
    exact congrArg some (Fin.cons_self_tail v)
theorem res_of_ev {p : OptionT (Prog Q R) α} {a : α} (e : ev o p = some a) : res o p.run = some (some a) := by
  unfold ev at e
  cases e' : res o p.run with
  | none => simp [e'] at e
  | some x => simp only [e', Option.bind_some, id] at e; rw [e]

section Aside
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} [IsEmpty Z] (ν : (z : Z') → PMF (V' z))

theorem serve_sure {σ : Type} (k : (x : Z) → σ → PMF (V x × σ)) (p : Prog (Z ⊕ Z') (Two V V') α) (F : α → Prop)
    (T : (z : Z') → Option (V' z)) (t : σ)
    (h : ∀ o : (x : Z ⊕ Z') → Two V V' x, (∀ z v, T z = some v → o (.inr z) = v) → ∃ a, res o p = some a ∧ F a) :
    ∀ r ∈ (lawWith k (p.serve (keeps ν) T) t).support, F r.1.1 := by
  have some' := h (fun x => match x with | .inl z => isEmptyElim z | .inr z => (T z).getD (ν z).support_nonempty.some)
    fun z v e => by simp [e]
  induction p generalizing T with
  | ret b =>
    intro r hr
    obtain ⟨a, e, ha⟩ := some'
    cases e
    rwa [mem_lawWith_pure.1 hr]
  | draw l f ih => obtain ⟨a, e, -⟩ := some'; cases e
  | ask x f ih =>
    cases x with
    | inl z => exact (IsEmpty.false z).elim
    | inr z =>
      intro r hr
      have again (v : V' z) (T' : (z : Z') → Option (V' z)) (hv : T' z = some v) (hT : ∀ y u, T y = some u → T' y = some u) :
          ∀ o : (x : Z ⊕ Z') → Two V V' x, (∀ z v, T' z = some v → o (.inr z) = v) → ∃ a, res o (f v) = some a ∧ F a :=
        fun o ho => by
          have := h o fun y u e => ho y u (hT y u e)
          rwa [res, ho z v hv] at this
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      cases e : T z with
      | some v =>
        simp only [keeps, e] at hy
        rw [mem_lawWith_pure.1 hy] at hr
        exact ih v T (again v T e fun _ _ => id) (again v T e (fun _ _ => id) _ fun z v e => by simp [e]) r hr
      | none =>
        simp only [keeps, e] at hy
        obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
        rw [(mem_lawWith_sample.1 hu).2] at hr
        have hT : ∀ y w, T y = some w → update T z (some u.1) y = some w := fun y w hw => by
          rw [update_of_ne (by rintro rfl; simp [e] at hw), hw]
        exact ih u.1 _ (again u.1 _ (update_self ..) hT) (again u.1 _ (update_self ..) hT _ fun z v e => by simp [e]) r hr

/-- A proposition that a program gives on all fixed answers holds with chance 1 under private random oracles. -/
theorem pr_aside (E : Env Z V) (p : Prog (Z ⊕ Z') (Two V V') Prop)
    (h : ∀ o : (x : Z ⊕ Z') → Two V V' x, ∃ a, res o p = some a ∧ a) : E.Pr (aside ν p) = 1 := by
  rw [Env.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun s _ => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun r hr => ?_, mean_const]
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact ind_pos (serve_sure ν _ p id _ s (fun o _ => h o) x hx)
end Aside
end Stateless.Steps.Honest
