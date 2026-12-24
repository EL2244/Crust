import Block.Signer.Proof.Figures
import Block.Signer.Proof.Masks
import Block.Signer.Witness.Proof
import Block.Signer.Witness.Points
/-! # The theorems on the signing layer for blocks -/
namespace BlockSigner.Main
theorem bound : Bound := bound_holds
theorem four_maps : Maps := maps
theorem in_numbers : Figure := figure
theorem on_messages : Messages := messages
theorem base_positive : Positive := positive
theorem covers_signing : Stronger := Late.Digest.stronger
theorem to_stock : ToStock := toStock_holds
theorem at_stock : AtStock := atStock
theorem sampler_charged : Masks := masks
theorem cheap : Cheap := Late.cheap
theorem tests_fair : Fair := fair
theorem accept_rates : Rates := rates
theorem points_rare : Points := points
theorem plain_pick : Plain := plain
theorem offset_parts : Offsets := offsets
theorem releases : Witness.Releases := Witness.releases
theorem forges : Witness.Forges := Witness.forges
theorem probes : Witness.Probes := Witness.probes
theorem repeated : Witness.Repeated := Witness.repeated
theorem refused : Witness.Refused := Witness.refused
theorem lost : Witness.Lost := Witness.lost
theorem late_file : Witness.LateFile := Witness.lateFile
theorem tight : Witness.Tight := Witness.tight
end BlockSigner.Main
