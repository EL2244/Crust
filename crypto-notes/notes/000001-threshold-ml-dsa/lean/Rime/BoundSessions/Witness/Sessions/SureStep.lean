import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Statement.Loose
import Rime.Witness.Live.SignBase
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Rime.Live.Sign
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
variable {ρ : Row} {W : World ρ.n} (τ : (z : Ora (signer ρ W)) → z.Ans) (g : Group (setting ρ W)) (a : Held (setting ρ W))
variable {τ g a}
theorem nd_values (g : Group (setting ρ W)) (a : Share (setting ρ W)) (u salt) : NoDraw (values g a u salt) :=
  nd_bind (nd_call _) fun _ => nd_bind (nd_each _ _ fun _ => nd_bind (nd_call _) fun _ => nd_map _ (nd_call _)) fun _ =>
  nd_bind (nd_call _) fun _ => nd_bind (nd_call _) fun _ => trivial
end Rime.BoundSessions.Model.Honest.Meet
