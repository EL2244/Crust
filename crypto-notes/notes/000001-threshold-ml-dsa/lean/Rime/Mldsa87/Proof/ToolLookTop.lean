import Rime.Mldsa87.Proof.GainsLooks
import Rime.Mldsa87.Proof.ToolLookClash
import Rime.Mldsa87.Proof.ToolLookEnter
import Rime.Mldsa87.Proof.ToolLookError
import Rime.Mldsa87.Proof.ToolLookGame
import Rime.Mldsa87.Proof.ToolLookLayer
import Rime.Mldsa87.Proof.ToolLookTurn
import Rime.Mldsa87.Proof.ToolLookWalk
namespace Quantum
open Quantum.Deep.Looks in
theorem factorLooks : FactorLooks :=
  factorLooks_of (game (core quiet turn (error shrinks) (clashes shrinks) (layer (grows enters))))
end Quantum
namespace Rime
theorem meetsLooks : MeetsLooks := meetsLooks_of Quantum.factorLooks
end Rime
