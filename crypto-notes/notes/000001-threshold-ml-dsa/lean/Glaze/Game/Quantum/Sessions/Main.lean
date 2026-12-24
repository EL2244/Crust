import Glaze.Game.Quantum.Proof.Sessions.Top
import Glaze.Game.Quantum.Proof.Sessions.AtCaps
import Glaze.Game.Quantum.Proof.Sessions.Circuits
import Glaze.Game.Quantum.Proof.Sessions.Hops
import Glaze.Game.Quantum.Proof.Sessions.Cut
import Glaze.Game.Quantum.Proof.Sessions.Tied
/-! # Glaze over the ideal check, against calls of all hashes in superposition: the theorems -/
namespace Glaze.Game.Quantum
theorem toKeyOnly : ToKeyOnly := Sessions.toKeyOnly_of Sessions.hops Sessions.cut Sessions.tied Sessions.ends
theorem toLattices : ToLattices := Sessions.toLattices_of toKeyOnly
theorem met : Met := Sessions.met
theorem solvers : Solvers := Sessions.solvers
theorem played : Played := Sessions.played
theorem namedCircuits : NamedCircuits := Sessions.namedCircuits
theorem allJoined : AllJoined := Sessions.allJoined_of toKeyOnly toLattices
theorem sizes : Sizes := Sessions.sizes
theorem readAtCaps : ReadAtCaps := Sessions.readAtCaps
theorem depths : Depths := Sessions.depths
theorem joinedAtCaps : JoinedAtCaps := Sessions.joinedAtCaps_of allJoined
theorem keyedForger : KeyedForger := Sessions.keyedForger_of joinedAtCaps
theorem crossed : Crossed := Sessions.crossed
end Glaze.Game.Quantum
