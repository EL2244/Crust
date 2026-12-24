import Graupel.Moves.Proof.Joined
import Graupel.Moves.Proof.MirrorAll
import Graupel.Moves.Proof.RareAll
import Graupel.Moves.Proof.SoundStart
/-! # Across resharing under adaptive corruption: all hops -/
namespace Graupel.Reshare.Moves
theorem hops : Hops := hops_of rarely Sound.sound Mirror.mirrors
end Graupel.Reshare.Moves
