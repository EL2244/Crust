import Adaptive.JUnbox
import SpongeJoin.LJRel
/-! What depends on ML-KEM or on the pad in Adaptive/JUnbox, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Classical
variable [Kit]
attribute [local irreducible] unifT

theorem up_via (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (b : BK) : (AX.up T).via (boxPA cd nk cm) b = T.via (boxP cd nk cm) b := by
  induction T generalizing b with
  | ret a => rfl
  | coin d k ih => simp only [AX.up, via, ih]
  | ask q k ih => simp only [AX.up, via, boxPA, Orc.map_bind', ih]
end Threshold.Moulin.Ora
