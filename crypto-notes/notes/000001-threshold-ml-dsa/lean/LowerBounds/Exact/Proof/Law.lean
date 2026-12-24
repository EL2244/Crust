import LowerBounds.Exact.Statement
/-! # Laws of programs with no calls

Every program of this folder becomes, once its calls are answered, a program on the empty set of calls. Its law is a
distribution, and sequencing programs is binding distributions. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Common
open scoped ENNReal

/-- A program with no calls. -/
abbrev Plain := Prog Empty (fun _ => Unit)
variable {α β γ σ : Type} {Q : Type} {R : Q → Type} {Q' : Type} {R' : Q' → Type}

/-! ## The monad laws of programs -/
theorem prog_bind_assoc (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem prog_bind_pure (p : Prog Q R α) : (p >>= fun a => pure a) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem prog_pure_bind (a : α) (f : α → Prog Q R β) : (pure a >>= f) = f a := rfl
theorem prog_map_eq (f : α → β) (p : Prog Q R α) : f <$> p = p >>= fun a => pure (f a) := rfl
theorem prog_bind_map (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : (f <$> p) >>= g = p >>= fun a => g (f a) := by
  rw [prog_map_eq, prog_bind_assoc]; rfl

/-! ## Laws -/
theorem law_eq (p : Plain α) : law p = (lawWith (fun x _ => Env.closed.answer x ()) p ()).map Prod.fst := by
  simp [law, Env.law, Env.closed, Env.fixed, PMF.pure_bind]

@[simp] theorem law_ret (a : α) : law (.ret a : Plain α) = PMF.pure a := by
  rw [law_eq]; simp [lawWith, PMF.pure_map]
@[simp] theorem law_pure (a : α) : law (pure a : Plain α) = PMF.pure a := law_ret a
@[simp] theorem law_draw {β : Type} (q : PMF β) (k : β → Plain α) : law (.draw q k) = q.bind fun b => law (k b) := by
  rw [law_eq]; simp only [lawWith, PMF.map_bind]; congr 1; funext b; rw [law_eq]
theorem law_bind (p : Plain α) (f : α → Plain β) : law (p >>= f) = (law p).bind fun a => law (f a) := by
  induction p with
  | ret a => simp only [law_ret, PMF.pure_bind]; rfl
  | draw q k ih =>
    show law (.draw q fun b => (k b).bind f) = _
    rw [law_draw, law_draw, PMF.bind_bind]
    exact congrArg _ (funext ih)
  | ask x k _ => exact x.elim
@[simp] theorem law_sample (q : PMF α) : law (sample q : Plain α) = q := by
  simp [sample, law_draw, PMF.bind_pure]
theorem law_map (f : α → β) (p : Plain α) : law (f <$> p) = (law p).map f := by
  rw [prog_map_eq, law_bind]; simp only [law_pure]; rfl
theorem law_sample_bind (q : PMF β) (f : β → Plain α) : law (sample q >>= f) = q.bind fun b => law (f b) := by
  rw [law_bind, law_sample]
theorem law_fixedHash (H : Bytes → Out) (x : Bytes) : law (fixedHash H x) = PMF.pure (H x) := law_pure _

/-- The chance that a program with no calls gives true. -/
def prob (p : Plain Bool) : ℝ≥0∞ := law p true
theorem prob_le_one (p : Plain Bool) : prob p ≤ 1 := PMF.coe_le_one _ _
theorem prob_ne_top (p : Plain Bool) : prob p ≠ ⊤ := PMF.apply_ne_top _ _
theorem prob_bind (p : Plain α) (f : α → Plain Bool) : prob (p >>= f) = ∑' a, law p a * prob (f a) := by
  rw [prob, law_bind, PMF.bind_apply]; rfl
theorem prob_bind_le {p : Plain α} {f g : α → Plain Bool} (h : ∀ a ∈ (law p).support, prob (f a) ≤ prob (g a)) :
    prob (p >>= f) ≤ prob (p >>= g) := by
  rw [prob_bind, prob_bind]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ (law p).support
  · exact mul_le_mul_right (h a ha) _
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]

/-! ## Serving calls -/
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = (p.serve h s) >>= fun a => (f a.1).serve h a.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show ((h x s) >>= fun r => ((k r.1) >>= f).serve h r.2) = (((h x s) >>= fun r => (k r.1).serve h r.2) >>= _)
    rw [prog_bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)

end LowerBounds.Exact
