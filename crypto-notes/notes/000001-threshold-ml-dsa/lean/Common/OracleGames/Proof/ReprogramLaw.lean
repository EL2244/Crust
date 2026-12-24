import Common.OracleGames.Statement.ReprogramForms
import Common.Prog
/-! # The game Reprogram: laws of binds, maps and draws, and the form with a forgotten entry -/
noncomputable section
namespace Common.Reprogram
open Classical Function
variable {X S Y α β : Type} [Fintype Y] [Nonempty Y]

theorem law_ret (new : Bool) (a : α) (T : X → Option Y) :
    law new (.ret a : Player X S Y α) T = .pure a := rfl
theorem law_pure (new : Bool) (a : α) (T : X → Option Y) :
    law new (pure a : Player X S Y α) T = .pure a := rfl
theorem law_draw {γ : Type} (new : Bool) (p : PMF γ) (k : γ → Player X S Y α) (T : X → Option Y) :
    law new (.draw p k) T = p.bind fun b => law new (k b) T := rfl
theorem law_ask_some (new : Bool) {x : X} {y : Y} (k : Y → Player X S Y α) {T : X → Option Y} (h : T x = some y) :
    law new (.ask (.ask x) k) T = law new (k y) T := by
  simp only [law, h]
theorem law_ask_none (new : Bool) {x : X} (k : Y → Player X S Y α) {T : X → Option Y} (h : T x = none) :
    law new (.ask (.ask x) k) T = (unif Y).bind fun y => law new (k y) (update T x (some y)) := by
  simp only [law, h]
theorem law_set (new : Bool) (p : PMF (X × S)) (k : X × S → Player X S Y α) (T : X → Option Y) :
    law new (.ask (.set p) k) T = p.bind fun z => (unif Y).bind fun y =>
      law new (k z) (if new then update T z.1 (some y) else T) := rfl

/-- The law of the result with the last table. -/
def lawT (new : Bool) : Player X S Y α → (X → Option Y) → PMF (α × (X → Option Y))
  | .ret a, T => .pure (a, T)
  | .draw p k, T => p.bind fun b => lawT new (k b) T
  | .ask (.ask x) k, T => match T x with
    | some y => lawT new (k y) T
    | none => (unif Y).bind fun y => lawT new (k y) (update T x (some y))
  | .ask (.set p) k, T => p.bind fun z => (unif Y).bind fun y =>
      lawT new (k z) (if new then update T z.1 (some y) else T)

theorem law_bind (new : Bool) (D : Player X S Y α) (f : α → Player X S Y β) (T : X → Option Y) :
    law new (D >>= f) T = (lawT new D T).bind fun r => law new (f r.1) r.2 := by
  change law new (D.bind f) T = _
  induction D generalizing T with
  | ret a => simp only [Prog.bind, lawT, PMF.pure_bind]
  | draw p k ih => simp only [Prog.bind, law, lawT, PMF.bind_bind, ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      cases h : T x <;> simp only [Prog.bind, law, lawT, h, PMF.bind_bind, ih]
    | set p => simp only [Prog.bind, law, lawT, PMF.bind_bind, ih]
theorem lawT_bind (new : Bool) (D : Player X S Y α) (f : α → Player X S Y β) (T : X → Option Y) :
    lawT new (D >>= f) T = (lawT new D T).bind fun r => lawT new (f r.1) r.2 := by
  change lawT new (D.bind f) T = _
  induction D generalizing T with
  | ret a => simp only [Prog.bind, lawT, PMF.pure_bind]
  | draw p k ih => simp only [Prog.bind, lawT, PMF.bind_bind, ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      cases h : T x <;> simp only [Prog.bind, lawT, h, PMF.bind_bind, ih]
    | set p => simp only [Prog.bind, lawT, PMF.bind_bind, ih]
theorem law_eq_lawT (new : Bool) (D : Player X S Y α) (T : X → Option Y) :
    law new D T = (lawT new D T).map Prod.fst := by
  induction D generalizing T with
  | ret a => simp only [law, lawT, PMF.pure_map]
  | draw p k ih => simp only [law, lawT, PMF.map_bind, ih]
  | ask x k ih =>
    cases x with
    | ask x => cases h : T x <;> simp only [law, lawT, h, PMF.map_bind, ih]
    | set p => simp only [law, lawT, PMF.map_bind, ih]
theorem law_map (new : Bool) (g : α → β) (D : Player X S Y α) (T : X → Option Y) :
    law new (g <$> D) T = (law new D T).map g := by
  change law new (D >>= fun a => pure (g a)) T = _
  rw [law_bind, law_eq_lawT, PMF.map_comp]
  rfl
theorem lawT_map (new : Bool) (g : α → β) (D : Player X S Y α) (T : X → Option Y) :
    lawT new (g <$> D) T = (lawT new D T).map fun r => (g r.1, r.2) := by
  change lawT new (D >>= fun a => pure (g a)) T = _
  rw [lawT_bind]
  rfl
theorem law_sample_bind {γ : Type} (new : Bool) (p : PMF γ) (k : γ → Player X S Y α) (T : X → Option Y) :
    law new (sample p >>= k) T = p.bind fun b => law new (k b) T := rfl

/-- A uniform value put at x gives the law of a table with no value at x. -/
theorem law_fill (new : Bool) (D : Player X S Y α) (T : X → Option Y) (x : X) :
    ((unif Y).bind fun y => law new D (update T x (some y))) = law new D (update T x none) := by
  induction D generalizing T with
  | ret a => simp only [law, PMF.bind_const]
  | draw p k ih => simp only [law]; rw [PMF.bind_comm]; simp only [ih]
  | ask x' k ih =>
    cases x' with
    | ask x' =>
      by_cases e : x' = x
      · subst e
        simp only [law, update_self, update_idem]
      · cases h : T x' with
        | some y' => simp only [law, update_of_ne e, h, ih]
        | none =>
          simp only [law, update_of_ne e, h]
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun y' => ?_)
          simp only [update_comm (Ne.symm e), ih]
    | set p =>
      simp only [law]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun z => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun y' => ?_)
      cases new with
      | false => simp only [Bool.false_eq_true, if_false, ih]
      | true =>
        simp only [if_true]
        by_cases e : z.1 = x
        · subst e
          simp only [update_idem, PMF.bind_const]
        · simp only [update_comm (Ne.symm e), ih]
/-- The same at a point that the table lacks. -/
theorem law_fill_none (new : Bool) (D : Player X S Y α) {T : X → Option Y} {x : X} (h : T x = none) :
    ((unif Y).bind fun y => law new D (update T x (some y))) = law new D T := by
  rw [law_fill, ← h, update_eq_self]
theorem law_set_forget (new : Bool) (p : PMF (X × S)) (k : X × S → Player X S Y α) (T : X → Option Y) :
    law new (.ask (.set p) k) T = p.bind fun z => law new (k z) (if new then update T z.1 none else T) := by
  rw [law_set]
  refine congrArg _ (funext fun z => ?_)
  cases new with
  | false => simp only [Bool.false_eq_true, if_false, PMF.bind_const]
  | true => simp only [if_true, law_fill]

theorem forgets : Forgets := by
  intro X S Y α _ _ D new T
  induction D generalizing T with
  | ret a => rfl
  | draw p k ih => simp only [law, lawForget, ih]
  | ask x k ih =>
    cases x with
    | ask x => cases h : T x <;> simp only [law, lawForget, h, ih]
    | set p => rw [law_set_forget]; simp only [lawForget, ih]
end Common.Reprogram
