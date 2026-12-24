import Rime.Proof.Identity.SessSpec
import Rime.Proof.IdentityClaims
noncomputable section
namespace Rime.Identity.Session
open Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound Rime.Model.Identity
def Sessions : Prop := EachOpen fun ℓ W C' ld y => ∀ δ d c A v N, Rarely W.identity δ → Pos v → v.Bounds Call.isOra A →
  Sends Call.isOra A N →
  (Rime.game _ c).chance A ≤ Bound.whole solvers (Open.signer ℓ W) (Sess.work ℓ) c C' ld A v N (opened C' y δ d)
def Both : Prop := EachOpen fun ℓ W C' ld y => ∀ δ d c A v N, Rarely W.identity δ → Pos v → v.Bounds Call.isOra A →
  Sends Call.isOra A N → Hedged A →
  (Rime.game _ c).chance A ≤ Model.Identity.whole (Open.signer ℓ W) δ d (Sess.work ℓ) c C' ld A v N (opened C' y δ d)
end Rime.Identity.Session
