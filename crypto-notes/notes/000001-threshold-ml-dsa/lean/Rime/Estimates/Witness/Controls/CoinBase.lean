import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Witness.Live.KeyEval
open Common
noncomputable section
namespace Rime.Estimates.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (ev ev_bind ev_map fixed_of_noDraw noDraw_bind noDraw_map)
variable {Z α β ι : Type} {V : Z → Type}
def Avoids (z : Z) : Prog Z V α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Avoids z (k b) | .ask y k => y ≠ z ∧ ∀ v, Avoids z (k v)
theorem Avoids.fixed {z : Z} {p : Prog Z V α} (h : Avoids z p) (g : (z : Z) → V z) (v : V z) :
    Common.fixed (update g z v) p = Common.fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask y k ih => show Common.fixed _ (k (update g z v y)) = Common.fixed g (k (g y)); rw [update_of_ne h.1]; exact ih _ (h.2 _)
theorem Avoids.bind {z : Z} {p : Prog Z V α} {f : α → Prog Z V β} (h : Avoids z p) (h' : ∀ a, Avoids z (f a)) :
    Avoids z (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Avoids.map {z : Z} {p : Prog Z V α} (f : α → β) (h : Avoids z p) : Avoids z (f <$> p) := h.bind fun _ => trivial
theorem Avoids.each {z : Z} : ∀ (n : ℕ) (f : Fin n → Prog Z V α), (∀ i, Avoids z (f i)) → Avoids z (Common.each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (Avoids.each n _ fun i => h i.succ).bind fun _ => trivial

end Rime.Estimates.Control
