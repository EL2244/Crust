import Common.Hops.Proof.Basic
/-! # The value of code with no draw on fixed oracles -/
noncomputable section
namespace Common.Hop
open Classical Function
variable {Z Z' α β ι : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z)

/-- The value of a program on the oracles g. At a draw it takes some value of the distribution, and NoDraw rules that out. -/
def eval : Prog Z V α → α
  | .ret a => a
  | .draw p k => eval (k p.support_nonempty.some)
  | .ask z k => eval (k (g z))
/-- The points that it calls, the last one first. -/
def asked : Prog Z V α → List Z
  | .ret _ => []
  | .draw p k => asked (k p.support_nonempty.some)
  | .ask z k => asked (k (g z)) ++ [z]
@[simp] theorem eval_pure (a : α) : eval g (pure a : Prog Z V α) = a := rfl
@[simp] theorem eval_ret (a : α) : eval g (.ret a : Prog Z V α) = a := rfl
@[simp] theorem eval_ask (z : Z) (k : V z → Prog Z V α) : eval g (.ask z k) = eval g (k (g z)) := rfl
@[simp] theorem eval_call (z : Z) : eval g (call z) = g z := rfl
@[simp] theorem eval_bind (p : Prog Z V α) (f : α → Prog Z V β) : eval g (p >>= f) = eval g (f (eval g p)) := by
  show eval g (p.bind f) = _
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem eval_map (f : α → β) (p : Prog Z V α) : eval g (f <$> p) = f (eval g p) := eval_bind g p _
@[simp] theorem eval_each {n : ℕ} (f : Fin n → Prog Z V α) : eval g (each n f) = fun i => eval g (f i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih => funext i; simp only [each, eval_bind, eval_pure, ih]; cases i using Fin.cases <;> rfl
theorem eval_via (r : (z : Z') → Prog Z V (V' z)) (p : Prog Z' V' α) : eval g (p.via r) = eval (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact (eval_bind g (r z) _).trans (ih _)
@[simp] theorem asked_pure (a : α) : asked g (pure a : Prog Z V α) = [] := rfl
@[simp] theorem asked_call (z : Z) : asked g (call z) = [z] := rfl
@[simp] theorem asked_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    asked g (p >>= f) = asked g (f (eval g p)) ++ asked g p := by
  show asked g (p.bind f) = _
  induction p with
  | ret a => exact (List.append_nil _).symm
  | draw p k ih => exact ih _
  | ask z k ih => exact (congrArg (· ++ [z]) (ih _)).trans (List.append_assoc ..)
@[simp] theorem asked_map (f : α → β) (p : Prog Z V α) : asked g (f <$> p) = asked g p := asked_bind g p _
theorem fixed_eval {p : Prog Z V α} (h : NoDraw p) : fixed g p = .pure (eval g p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
/-- Under the logger, the log grows by the watched points that the code calls. -/
theorem eval_logger (watch : Z → Bool) (p : Prog Z V α) (l : Seen V) : eval g (p.serve (logger watch) l) =
    (eval g p, ((asked g p).filter watch).map (fun z => ⟨z, g z⟩) ++ l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact ih _ l
  | ask z k ih =>
    refine (ih (g z) _).trans ?_
    by_cases h : watch z <;> simp [asked, h, List.filter_append]
theorem eval_reads (l : List Z) : eval g (reads l : Prog Z V _) = l.map fun z => ⟨z, g z⟩ := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [reads, ih]

/-! ## Code with no draw -/
variable {g}
theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  show NoDraw (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_map {p : Prog Z V α} (f : α → β) (h : NoDraw p) : NoDraw (f <$> p) := noDraw_bind h fun _ => trivial
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_via {r : (z : Z') → Prog Z V (V' z)} {p : Prog Z' V' α} (h : NoDraw p) (hr : ∀ z, NoDraw (r z)) :
    NoDraw (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact noDraw_bind (p := r z) (hr z) fun v => ih v (h v)
theorem noDraw_serve {σ : Type} {r : (z : Z') → σ → Prog Z V (V' z × σ)} {p : Prog Z' V' α} (h : NoDraw p)
    (hr : ∀ z s, NoDraw (r z s)) (s : σ) : NoDraw (p.serve r s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact noDraw_bind (p := r z s) (hr z s) fun v => ih v.1 (h v.1) v.2
theorem noDraw_optionBind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : NoDraw p.run)
    (h' : ∀ a, NoDraw (f a).run) : NoDraw (p >>= f).run := noDraw_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem noDraw_optionMapM {l : List ι} {f : ι → OptionT (Prog Z V) α} (h : ∀ i, NoDraw (f i).run) : NoDraw (l.mapM f).run := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_optionBind (h i) fun _ => noDraw_optionBind ih fun _ => trivial
theorem noDraw_optionForM {l : List ι} {f : ι → OptionT (Prog Z V) Unit} (h : ∀ i, NoDraw (f i).run) : NoDraw (l.forM f).run := by
  induction l with
  | nil => trivial
  | cons i l ih => exact noDraw_optionBind (h i) fun _ => ih

/-! ## Code that may fail -/
variable (g)
@[simp] theorem eval_optionBind (p : OptionT (Prog Z V) α) (f : α → OptionT (Prog Z V) β) :
    eval g (p >>= f).run = (eval g p.run).bind fun a => eval g (f a).run := by
  refine (eval_bind g p.run _).trans ?_
  cases eval g p.run <;> rfl
@[simp] theorem eval_optionPure (a : α) : eval g (pure a : OptionT (Prog Z V) α).run = some a := rfl
@[simp] theorem eval_optionFail : eval g (failure : OptionT (Prog Z V) α).run = none := rfl
@[simp] theorem eval_optionLift (p : Prog Z V α) : eval g (OptionT.lift p).run = some (eval g p) := eval_bind g p _
@[simp] theorem eval_optionMap (f : α → β) (p : OptionT (Prog Z V) α) : eval g (f <$> p).run = (eval g p.run).map f := by
  refine (eval_bind g p.run _).trans ?_
  cases eval g p.run <;> rfl
theorem eval_optionMapM (l : List ι) (f : ι → OptionT (Prog Z V) α) :
    eval g (l.mapM f).run = l.mapM fun i => eval g (f i).run := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_optionBind, ih, eval_optionPure]; rfl
theorem eval_optionForM (l : List ι) (f : ι → OptionT (Prog Z V) Unit) :
    eval g (l.forM f).run = some () ↔ ∀ i ∈ l, eval g (f i).run = some () := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have : eval g ((i :: l).forM f).run = (eval g (f i).run).bind fun _ => eval g (l.forM f).run := eval_optionBind g (f i) _
    rw [this, List.forall_mem_cons, ← ih]; cases h : eval g (f i).run <;> simp
end Common.Hop
