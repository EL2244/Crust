import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesTop
import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesOpen
import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesPlant
import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesClash
import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesEcho
/-! # The step to private tables -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem toTables : ToTables := Veiled.toTables_of (Veiled.opened Veiled.keeps) Veiled.tidied Veiled.planted Veiled.clashed (Veiled.guessed Veiled.keeps)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
