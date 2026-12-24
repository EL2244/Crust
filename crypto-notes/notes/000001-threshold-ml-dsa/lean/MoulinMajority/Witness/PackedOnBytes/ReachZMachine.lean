import MoulinMajority.Witness.OnBytes.Low
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals (Does hashOf)
abbrev Below := (Wit.Mid Tri).σ × (Wit.Lows kit).σ
def namedOf (T : Table Tri) (j i : Sit) : Option (PairStreams × PairStreams) := if i = j then none else some (T j i, T i j)
def Mute (T : Table Tri) : Prop := ∀ (i j : Sit) (u : Use), u ≠ .online → 3 ≤ i.val → 3 ≤ j.val → T i j u = 0
end MoulinMajority.ByteMove.PkWit.R5
