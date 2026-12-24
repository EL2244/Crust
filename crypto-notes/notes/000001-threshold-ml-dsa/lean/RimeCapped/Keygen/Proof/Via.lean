import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import RimeCapped.Statement.Keygen.Game
import Shared.Games.Base.MeanRime
/-! # The verdict reads its hash through a route -/
open Common Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Sess
open Classical Shared.Games
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_call (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x := bind_pure (r x)
variable (f : Bytes → Prog Q R Out)
theorem pointOf_via (k msg y) : pointOf f k msg y = (pointOf call k msg y : P _).via f := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure, via_call]
theorem verdict_via {G : Setting} (T : Signer G) (c k l ctx M' y) :
    verdict T c f k l ctx M' y = (verdict T c call k l ctx M' y : P _).via f := by
  simp only [verdict, Hop.via_bind, Hop.via_pure, ← pointOf_via]
end RimeCapped.Keygen.Sess
