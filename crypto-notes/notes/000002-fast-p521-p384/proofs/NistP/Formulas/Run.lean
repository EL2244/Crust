import NistP.Formulas.Slp

/-!
# A straight-line program read as a list of equations

`Slp.Run env lines k` unfolds, for a concrete program, to
`∃ v₁, v₁ = e₁ ∧ ∃ v₂, v₂ = e₂ ∧ … ∧ k (env ++ [v₁, v₂, …])`: one name and one equation a line,
with nothing expanded. This file needs no library beyond Lean's core.
-/
namespace NistP

universe u

variable {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The lines as nested equations, followed by a statement `k` about all variables. -/
def Slp.Run (env : List R) : List Expr → (List R → Prop) → Prop
  | [], k => k env
  | e :: es, k => ∃ v, v = e.eval env ∧ Slp.Run (env ++ [v]) es k

theorem Slp.run_iff (es : List Expr) (env : List R) (k : List R → Prop) :
    Slp.Run env es k ↔ k (Slp.runLines env es) := by
  induction es generalizing env with
  | nil => exact Iff.rfl
  | cons e es ih =>
    constructor
    · rintro ⟨v, rfl, h⟩
      exact (ih _).1 h
    · intro h
      exact ⟨_, rfl, (ih _).2 h⟩

/-- What the result of a program says about its lines. -/
theorem Slp.run_of_eval (s : Slp) (inp res : List R) (h : s.eval inp = res) :
    Slp.Run inp s.lines (fun env => s.outs.map (fun i => env.getD i ((0 : Int) : R)) = res) :=
  (Slp.run_iff _ _ _).2 h

/-- The converse: values that satisfy the lines give the result. -/
theorem Slp.eval_of_run (s : Slp) (inp res : List R)
    (h : Slp.Run inp s.lines (fun env => s.outs.map (fun i => env.getD i ((0 : Int) : R)) = res)) :
    s.eval inp = res :=
  (Slp.run_iff _ _ _).1 h

/-- The same with `∀` and `→`: `∀ v₁, v₁ = e₁ → ∀ v₂, v₂ = e₂ → … → k (env ++ [v₁, v₂, …])`. -/
def Slp.RunAll (env : List R) : List Expr → (List R → Prop) → Prop
  | [], k => k env
  | e :: es, k => ∀ v, v = e.eval env → Slp.RunAll (env ++ [v]) es k

theorem Slp.runAll_iff (es : List Expr) (env : List R) (k : List R → Prop) :
    Slp.RunAll env es k ↔ k (Slp.runLines env es) := by
  induction es generalizing env with
  | nil => exact Iff.rfl
  | cons e es ih =>
    constructor
    · intro h
      exact (ih _).1 (h _ rfl)
    · rintro h v rfl
      exact (ih _).2 h

/-- The results as a conjunction `r₁ = v₁ ∧ …` turned into hypotheses of `G`. -/
def Slp.OutsImply : List R → List R → Prop → Prop
  | r :: rs, v :: vs, G => r = v → Slp.OutsImply rs vs G
  | _, _, G => G

omit [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] in
theorem Slp.OutsImply.self (vs : List R) {G : Prop} (h : Slp.OutsImply vs vs G) : G := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih (h rfl)

/-- To prove `G` from a program's result, name every line, assume its equation, and assume
`result = variable` for each result. For long programs this form is much quicker to take apart
(by `intro`) than the nested `∃`. -/
theorem Slp.elim (s : Slp) {inp res : List R} (h : s.eval inp = res) {G : Prop}
    (k : Slp.RunAll inp s.lines (fun env =>
      Slp.OutsImply res (s.outs.map (fun i => env.getD i ((0 : Int) : R))) G)) : G := by
  subst h
  exact Slp.OutsImply.self _ ((Slp.runAll_iff _ _ _).1 k)

/-! The same with the variables kept as a function of their number, so that the kernel unfolds a
long program in quadratic instead of cubic time. -/

/-- Evaluation with the variables given by a function. -/
def Expr.evalF (f : Nat → R) : Expr → R
  | .var i => f i
  | .const c => (c : R)
  | .add a b => a.evalF f + b.evalF f
  | .sub a b => a.evalF f - b.evalF f
  | .neg a => - a.evalF f
  | .smul c a => (c : R) * a.evalF f
  | .mul a b => a.evalF f * b.evalF f
  | .sq a => a.evalF f * a.evalF f

theorem Expr.evalF_getD (env : List R) (e : Expr) :
    e.evalF (fun i => env.getD i ((0 : Int) : R)) = e.eval env := by
  induction e <;> simp only [Expr.evalF, Expr.eval, *]

def Slp.RunF (n : Nat) (f : Nat → R) : List Expr → ((Nat → R) → Prop) → Prop
  | [], k => k f
  | e :: es, k => ∀ v, v = e.evalF f →
      Slp.RunF (n + 1) (fun j => cond (Nat.beq j n) v (f j)) es k

theorem Slp.runF_iff (es : List Expr) (env : List R) (k : (Nat → R) → Prop) :
    Slp.RunF env.length (fun i => env.getD i ((0 : Int) : R)) es k ↔
      k (fun i => (Slp.runLines env es).getD i ((0 : Int) : R)) := by
  induction es generalizing env with
  | nil => exact Iff.rfl
  | cons e es ih =>
    have key : ∀ v : R, (fun j => cond (Nat.beq j env.length) v (env.getD j ((0 : Int) : R)))
        = fun j => (env ++ [v]).getD j ((0 : Int) : R) := by
      intro v; funext j
      rcases Nat.lt_trichotomy j env.length with h | h | h
      · have : Nat.beq j env.length = false := by
          cases hb : Nat.beq j env.length
          · rfl
          · have := Nat.eq_of_beq_eq_true hb; omega
        simp [this, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      · subst h; simp [List.getD_eq_getElem?_getD]
      · have : Nat.beq j env.length = false := by
          cases hb : Nat.beq j env.length
          · rfl
          · have := Nat.eq_of_beq_eq_true hb; omega
        rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        rfl
    have len : ∀ v : R, env.length + 1 = (env ++ [v]).length := by intro v; simp
    constructor
    · intro h
      have := h _ (Expr.evalF_getD env e).symm
      rw [key, len (e.eval env)] at this
      exact (ih _).1 this
    · intro h v hv
      rw [Expr.evalF_getD] at hv
      subst hv
      rw [key, len (e.eval env)]
      exact (ih _).2 h

/-- `Slp.elim` in a form that the kernel unfolds faster. -/
theorem Slp.elimF (s : Slp) {inp res : List R} (h : s.eval inp = res) {G : Prop}
    (k : Slp.RunF inp.length (fun i => inp.getD i ((0 : Int) : R)) s.lines (fun f =>
      Slp.OutsImply res (s.outs.map f) G)) : G := by
  subst h
  exact Slp.OutsImply.self _ ((Slp.runF_iff _ _ _).1 k)

end NistP
