import MoulinTracked.Signer.Proof.Cheap
import MoulinTracked.Signer.Proof.Figures
import MoulinTracked.Signer.Proof.Tie
import MoulinTracked.Signer.Witness.Controls
import MoulinTracked.Signer.Witness.Zero
/-! # The theorems on the ideal signer, for any kit -/
namespace MoulinTracked.Signer.Main
theorem general : General := Signer.general
theorem lines18 : Lines18 := lines18_holds
theorem lines35 : Lines35 := lines35_holds
theorem per_block : PerBlock := perBlock
theorem in_numbers : Figure := figure
theorem four : Four := four_holds
theorem same_game : Tie := tie
theorem base_positive : Positive := positive
theorem to_stock : ToStock := toStock_holds
theorem at_stock : AtStock := atStock
theorem cheap : Cheap := Signer.cheap
theorem met : Witness.Met := Signer.met
theorem signs : Witness.Signs := Witness.signs
theorem premised : Witness.Premised := Witness.premised
theorem forges : Witness.Forges := Witness.forges
theorem probes : Witness.Probes := Witness.probes
theorem refused : Witness.Refused := Witness.refused
theorem undrawn : Witness.Undrawn := Witness.undrawn
theorem needed : Witness.Needed := Witness.needed
end MoulinTracked.Signer.Main
