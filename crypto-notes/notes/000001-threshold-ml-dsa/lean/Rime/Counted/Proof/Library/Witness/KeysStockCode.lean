import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Met.Keys
open Classical Function Shared.Games Shared.GamesRime Common

variable {Q α β : Type} {R : Q → Type}
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_then {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (l : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun b => ih b (l b)
theorem leaves_after {p : Prog Q R α} {f : α → Prog Q R β} {P' : β → Prop} (hf : ∀ a, Leaves P' (f a)) :
    Leaves P' (p >>= f) := leaves_then (leaves_any p) fun a _ => hf a
end Cost.Met.Keys
