import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.BoundSessions.Witness.InnerControls.KeyBase
import Rime.Witness.Controls.SeizeBase
namespace Rime.BoundSessions.Model.Controls
export Rime.Witness.Controls (xorBytes_twice)
end Rime.BoundSessions.Model.Controls
noncomputable section
namespace Rime.BoundSessions.Model.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
variable {G : Setting} {T : Signer G}
variable (g : (z : Ora T) → z.Ans)
def viewAt (V : Dig) (k : ℕ) (es : Party G → Entry G) : Dig := g (.h (.view V k ((parties G).map fun j => g (.h (.entry (es j)))) []))
theorem val_viewAt (V k es) : Live.val g (view V k es) = some (viewAt g V k es) := by
  rw [view, val_bind, val_mapM _ _ _ (fun j => g (.h (.entry (es j)))) fun _ _ => rfl]; rfl
def idAt (K : Key) (sid : Dig) (i j : Party G) : Dig := G.W.prf.use K (.id (256 * pairNumber i j) (g (.h (.id sid))))
theorem val_idAt (K sid i j) : Live.val g (keyId K sid i j) = some (idAt g K sid i j) := rfl
theorem val_unbox (seed gid i) {x : Bytes} (h : x.length ≤ 32 * G.width) :
    Live.val g (unbox seed gid i (xorBytes x (B.bytes (g (.h (.box seed (g (.h (.mac seed gid i x))))))), g (.h (.mac seed gid i x)))) = some x := by
  simp only [unbox, val_bind, val_H, Option.bind_some, val_test, val_pure]
  rw [xorBytes_twice (m := 32 * G.width) h, if_pos rfl]; rfl
end Rime.BoundSessions.Model.Controls
