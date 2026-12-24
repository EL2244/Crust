import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesTop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesOpen
import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesPlant
import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesEcho
/-! # The step to private tables -/
namespace MoulinMajority.Adaptive.Sealed.Keys
theorem toTables : ToTables := Veiled.toTables_of (Veiled.opened Veiled.keeps) Veiled.planted (Veiled.guessed Veiled.keeps)
end MoulinMajority.Adaptive.Sealed.Keys
