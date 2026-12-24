import Witnesses.Actions
import Witnesses.ShardData
/-! The table of ShardData, in 33 parts of up to eight entries. -/
namespace Link.Witness
open TowerField Leaf
/-- the entries 8j to 8j + 7 give their nullifiers -/
def Chunk (j : Nat) : Prop := ∀ p ∈ (table.drop (8 * j)).take 8, (dummy 48 p.1).nf (par 48) = p.2
end Link.Witness
