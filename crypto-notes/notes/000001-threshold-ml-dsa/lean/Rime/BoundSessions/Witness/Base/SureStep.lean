import Rime.BoundSessions.Witness.Base.SureSpec
import Rime.Witness.Live.SignBase
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model.Honest.Meet
open Classical Finset Function Common Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Rime.Live.Sign
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
variable {ρ : Row} {W : World ρ.n}
def masksAt (a : Held (setting ρ W)) (S : SignerSet (setting ρ W)) (lab : Dig) : Vec 5 Fq := ∑ j, if a.i < j then
  (if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0) else
  -(if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0)
end Rime.BoundSessions.Model.Honest.Meet
