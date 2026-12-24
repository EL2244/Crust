import Glaze.Game.Quantum.Databases.Proof.Follows
import Glaze.Game.Quantum.Databases.Proof.Rarely
import Glaze.Game.Quantum.Databases.Proof.Sizes
import Glaze.Game.Quantum.Databases.Witness
/-! # The two tools on compressed databases hold -/
namespace Glaze.Game.Quantum.Databases
theorem rarely : Rarely := Proof.rarely_holds
theorem follows : Follows := Proof.follows_holds
theorem digestSizes : DigestSizes := Proof.digestSizes
theorem gradedMet : Witness.Changing := Witness.changing
end Glaze.Game.Quantum.Databases
