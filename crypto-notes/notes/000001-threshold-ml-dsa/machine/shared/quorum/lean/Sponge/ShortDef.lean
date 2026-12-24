import Sponge.Mid
/-! The states of the simulator's table, programs on the oracle on blocks, and the first bytes of a state. -/
namespace Threshold.Sponge
open Skel Classical
open E2E (Y bytesOf unifT)

def Sim.states (s : Sim) : List St := s.pairs.flatMap fun e => [e.1, e.2]
/-- The oracle on blocks: the first bytes of the value at (d, M, i) are block i of the output of d on M. -/
abbrev Blocks := Prog XQ St
def front (r : Nat) (s : St) : Bytes := ((List.finRange 200).take r).map fun i => (s i).val
end Threshold.Sponge
