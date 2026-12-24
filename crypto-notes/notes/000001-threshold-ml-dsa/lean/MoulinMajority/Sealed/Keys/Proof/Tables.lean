import MoulinMajority.Sealed.Keys.Proof.TablesTop
import MoulinMajority.Sealed.Keys.Proof.TablesThin
import MoulinMajority.Sealed.Keys.Proof.TablesLevels
import MoulinMajority.Sealed.Keys.Proof.TablesHalves
/-! # The step to private tables -/
namespace MoulinMajority.Sealed.Keys
theorem toTables : ToTables := toTables_of thinned drawsHidden coinsHidden Halves.halvesHidden Halves.keptSafe Halves.keysNamed keysHidden
end MoulinMajority.Sealed.Keys
