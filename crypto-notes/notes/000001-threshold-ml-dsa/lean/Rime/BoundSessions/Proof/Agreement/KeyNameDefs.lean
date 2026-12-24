import Rime.BoundSessions.Proof.Agreement.KeyPairGive
import Rime.BoundSessions.Proof.KeyGeneration.NameDefs
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' atop)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Cell Cell.law route)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (initial)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP.Hid
export Rime.BoundSessions.Keygen.NP.Hid (host κ)
end Rime.BoundSessions.Agreement.Keygen.NP.Hid
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
namespace Hid
def layer (C' : PieceSet G) (ld : Party G) (c : Event) := atop (laws Ora.law Cell.law) (unif _) (initial T) (host C' ld)
  fun a s => (ending T c a s).via (κ none).route
end Hid
end Rime.BoundSessions.Agreement.Keygen.NP
