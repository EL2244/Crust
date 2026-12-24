import Common.Hops.Proof.BoxBase
import Common.OracleGames.Proof.ReprogramWhole
/-! # In the game ReprogramMany, a forgotten value may be drawn at once -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {X S Y α γ : Type} [Fintype Y] [Nonempty Y]

def forget (l : List X) (T : X → Option Y) : X → Option Y := fun x => if x ∈ l then none else T x
theorem law_some (new : Bool) {x : X} {y : Y} (k : Y → ReprogramMany.Player X S Y α) {T : X → Option Y} (h : T x = some y) :
    ReprogramMany.law new (.ask (.ask x) k) T = ReprogramMany.law new (k y) T := by rw [ReprogramMany.law, h]
theorem law_none (new : Bool) {x : X} (k : Y → ReprogramMany.Player X S Y α) {T : X → Option Y} (h : T x = none) :
    ReprogramMany.law new (.ask (.ask x) k) T = (unif Y).bind fun y => ReprogramMany.law new (k y) (update T x (some y)) := by
  rw [ReprogramMany.law, h]
theorem law_set (new : Bool) (p : PMF (List X × S)) (k : List X × S → ReprogramMany.Player X S Y α) (T : X → Option Y) :
    ReprogramMany.law new (.ask (.set p) k) T = p.bind fun z => ReprogramMany.law new (k z) (if new then forget z.1 T else T) := by
  rw [ReprogramMany.law]; congr 1; funext z; congr 1; funext x; cases new <;> simp [forget]
omit [Fintype Y] [Nonempty Y] in
theorem forget_in {l : List X} {x : X} (h : x ∈ l) (T : X → Option Y) (y : Option Y) : forget l (update T x y) = forget l T := by
  funext w; unfold forget; split_ifs with e
  · rfl
  · exact update_of_ne (fun c : w = x => e (by rw [c]; exact h)) _ _
omit [Fintype Y] [Nonempty Y] in
theorem forget_out {l : List X} {x : X} (h : x ∉ l) (T : X → Option Y) (y : Option Y) :
    forget l (update T x y) = update (forget l T) x y := by
  funext w; by_cases e : w = x
  · subst e; simp [forget, h]
  · simp [forget, update_of_ne e]
theorem law_fill (new : Bool) (D : ReprogramMany.Player X S Y α) {T : X → Option Y} {x : X} (h : T x = none) :
    ((unif Y).bind fun y => ReprogramMany.law new D (update T x (some y))) = ReprogramMany.law new D T := by
  induction D generalizing T with
  | ret a => exact PMF.bind_const _ _
  | draw p k ih =>
    show ((unif Y).bind fun y => p.bind fun b => _) = p.bind fun b => _
    rw [PMF.bind_comm]; exact congrArg _ (funext fun b => ih b h)
  | ask c k ih =>
    rcases c with w | p
    · by_cases e : w = x
      · subst e; rw [law_none new k h]
        exact congrArg _ (funext fun y => law_some new k (update_self ..))
      · cases hw : T w with
        | some v =>
          rw [law_some new k hw, ← ih v h]
          exact congrArg _ (funext fun y => law_some new k (by rw [update_of_ne e, hw]))
        | none =>
          have (y : Y) := law_none new k (T := update T x (some y)) (by rw [update_of_ne e, hw])
          simp only [this]; rw [law_none new k hw, PMF.bind_comm]
          refine congrArg _ (funext fun v => ?_)
          rw [← ih v (T := update T w (some v)) (by rw [update_of_ne (Ne.symm e), h])]
          exact congrArg _ (funext fun y => by rw [update_comm e])
    · simp only [law_set]; rw [PMF.bind_comm]; refine congrArg _ (funext fun z => ?_)
      cases new
      · exact ih z h
      · by_cases e : x ∈ z.1
        · simp only [if_true, forget_in e]; exact PMF.bind_const _ _
        · simp only [if_true, forget_out e]; exact ih z (by simp [forget, h])
theorem unif_cons (n : ℕ) (F : Y → (Fin n → Y) → PMF γ) : ((unif (Fin (n + 1) → Y)).bind fun y => F (y 0) fun i => y i.succ) =
    (unif Y).bind fun a => (unif (Fin n → Y)).bind fun b => F a b := by
  rw [← Reprogram.unif_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Y), Reprogram.unif_prod]; rfl
theorem law_write (new : Bool) (D : ReprogramMany.Player X S Y α) (l : List X) (T : X → Option Y) :
    ((unif (Fin l.length → Y)).bind fun y => ReprogramMany.law new D (Redraw.write T l y)) = ReprogramMany.law new D (forget l T) := by
  induction l generalizing T with
  | nil => exact (PMF.bind_const _ _).trans (congrArg _ (funext fun x => by simp [forget]))
  | cons x l ih =>
    refine (unif_cons l.length fun a b => ReprogramMany.law new D (Redraw.write (update T x (some a)) l b)).trans ?_
    simp only [ih]
    by_cases e : x ∈ l
    · simp only [forget_in e]
      exact (PMF.bind_const _ _).trans (congrArg _ (funext fun w => by
        unfold forget; by_cases c : w = x <;> simp [c, e]))
    · have (a : Y) : forget l (update T x (some a)) = update (forget (x :: l) T) x (some a) := by
        funext w; by_cases c : w = x
        · subst c; simp [forget, e]
        · simp [forget, c]
      simp only [this]; exact law_fill new D (by simp [forget])
end Common.Hop.Rule
