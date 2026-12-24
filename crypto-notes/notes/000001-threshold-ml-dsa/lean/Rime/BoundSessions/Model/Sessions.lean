import Rime.BoundSessions.Model.Signing
import Rime.Model.Game
/-! # Bound sessions: the steps of a session in the forgery game

The forgery game with bound sessions is in Rime.BoundSessions.Model.Game. This module gives what it runs for a session
request: the steps of Rime.BoundSessions.Model.Signing, with no cap. -/
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}
export Rime.Model (setting Tests noTests Message Keys Log Counts Released Output Face typed bytes both)
/-- The signer with bound sessions of a row in a world, as a signing form that the game runs. -/
abbrev signer (ρ : Row) (W : World ρ.n) := Masked.signer ρ W

/-- What a process keeps under each handle for Commit, for Reveal and for Sign. -/
abbrev Store (ρ : Row) (W : World ρ.n) := Masked.Link ρ W
/-- Room for each step: the forgery game refuses nothing at a cap. -/
def free : Room := ⟨true, true, fun _ => true⟩
/-- The steps Offer, Commit, Reveal and Sign, on a group that Check gave and the share that Load gave. -/
def session (g : Group (setting ρ W)) (a : Share (setting ρ W)) (y : Masked.Req ρ W) (s : Store ρ W) :
    Masked.Z ρ W (Option y.Rep × Store ρ W × List (Note (setting ρ W))) := Masked.step g a free y s

end Rime.BoundSessions.Model
