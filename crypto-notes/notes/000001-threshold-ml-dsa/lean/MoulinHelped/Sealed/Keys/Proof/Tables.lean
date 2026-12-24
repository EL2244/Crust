import MoulinHelped.Sealed.Keys.Proof.TablesTop
import MoulinHelped.Sealed.Keys.Proof.TablesThin
import MoulinHelped.Sealed.Keys.Proof.TablesLevels
import MoulinHelped.Sealed.Keys.Proof.TablesHalves
/-! # The step to private tables -/
namespace MoulinHelped.Sealed.Keys
theorem toTables : ToTables := toTables_of thinned drawsHidden coinsHidden Halves.halvesHidden Halves.keptSafe Halves.keysNamed keysHidden
end MoulinHelped.Sealed.Keys
