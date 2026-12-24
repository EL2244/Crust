import Refine.MoulinMajorityFull.Proof.JoinEval
import Refine.MoulinMajorityFull.Proof.LocalFlow
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Common
variable {α β : Type} {Q : Type} {R : Q → Type} {σ : Type} (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed)

@[simp] theorem runP_pure (a : α) (s : σ) (f : Feed) : runP ch ans (pure a : Prog Q R α) s f = (a, s, f) := rfl
@[simp] theorem runP_call (q : Q) (s : σ) (f : Feed) : runP ch ans (call q : Prog Q R (R q)) s f = ans q s f := rfl
theorem runP_bind (p : Prog Q R α) (g : α → Prog Q R β) (s : σ) (f : Feed) :
    runP ch ans (p >>= g) s f = runP ch ans (g (runP ch ans p s f).1) (runP ch ans p s f).2.1 (runP ch ans p s f).2.2 := by
  induction p generalizing s f with
  | ret a => rfl
  | ask q k ih => exact ih _ _ _
  | draw p k ih =>
    show runP ch ans (Prog.draw p fun b => (k b).bind g) s f = _
    simp only [runP]
    split
    · split <;> exact ih _ _ _
    · exact ih _ _ _
theorem runP_map (p : Prog Q R α) (g : α → β) (s : σ) (f : Feed) :
    runP ch ans (g <$> p) s f = (g (runP ch ans p s f).1, (runP ch ans p s f).2.1, (runP ch ans p s f).2.2) := by
  rw [map_eq_pure_bind, runP_bind]; rfl
end Refine.MoulinMajorityFull
