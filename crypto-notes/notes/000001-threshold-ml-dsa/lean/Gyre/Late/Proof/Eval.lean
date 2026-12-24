import Common.Tools.Prog
import Common.Oracle
/-! # Programs with no draw, on fixed answers -/
noncomputable section
namespace Gyre.Late
open Common
variable {Z Q : Type} {V : Z → Type} {R : Q → Type} {α β : Type}

/-- The result of a program with no draw, on the answers `g`. A draw, which never comes, gives the first value. -/
def run (g : (z : Z) → V z) (d : α) : Prog Z V α → α
  | .ret a => a | .draw .. => d | .ask z k => run g d (k (g z))
theorem via_const (g : (z : Z) → V z) (d : α) {c : Prog Z V α} (h : NoDraw c) :
    (c.via fun z => (pure (g z) : Prog Q R (V z))) = pure (run g d c) := by
  induction c with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => simp only [Prog.via, run]; exact ih _ (h _)
theorem run_eq (g : (z : Z) → V z) (d d' : α) {c : Prog Z V α} (h : NoDraw c) : run g d c = run g d' c := by
  induction c with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem nodraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem nodraw_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem nodraw_bind {c : Prog Z V α} {f : α → Prog Z V β} (hc : NoDraw c) (hf : ∀ a, NoDraw (f a)) : NoDraw (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw p k ih => exact hc.elim
  | ask z k ih => exact fun v => ih v (hc v)
theorem nodraw_map {c : Prog Z V α} (f : α → β) (hc : NoDraw c) : NoDraw (f <$> c) :=
  nodraw_bind hc fun _ => trivial
theorem run_bind (g : (z : Z) → V z) (d : β) {c : Prog Z V α} {f : α → Prog Z V β} (hc : NoDraw c) (d' : α) :
    run g d (c >>= f) = run g d (f (run g d' c)) := by
  induction c with
  | ret a => rfl
  | draw p k ih => exact hc.elim
  | ask z k ih => exact ih _ (hc _)
theorem serve_const {σ : Type} (g : (z : Z) → V z) (d : α) {c : Prog Z V α} (h : NoDraw c) (s : σ) :
    c.serve (fun z s => (pure (g z, s) : Prog Q R (V z × σ))) s = pure (run g d c, s) := by
  induction c with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => simp only [Prog.serve, run]; exact ih _ (h _)
end Gyre.Late
