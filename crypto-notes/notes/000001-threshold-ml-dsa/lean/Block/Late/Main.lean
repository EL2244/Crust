import Block.Late.Proof.Joined.Drawn
import Block.Late.Proof.Exact
import Block.Late.Witness.Parts
import Block.Late.Witness.Engine
import Block.Joined.Main
/-! # The theorems on blocks with late approval -/
namespace Block.Late.Main

theorem exact : Exact := Late.exact
theorem to_core : ToCore := toCore_holds
theorem core_simulated : Simulated := simulated
theorem online : Online := online_holds
theorem reduction_counts : Counted := counted
theorem one_signer : Tie := tie
theorem secure : Lines := lines
theorem in_numbers : Figure := figure
/-! ## On the lattice engine -/
theorem toss_is_coin : Joined.Tosses := Joined.tosses
theorem joined_translates : Joined.Translates := Joined.translates
theorem joined_to_scheme : Joined.ToScheme := Joined.toScheme Block.Joined.engine_gives Block.Joined.layouts_fit
theorem joined_counts : Joined.Counted := Joined.counted
theorem joined_secure : Joined.Lines := Joined.lines joined_to_scheme
theorem joined_numbers : Joined.Figure := Joined.figure joined_to_scheme
/-! ## Witnesses and controls -/
theorem signs : Witness.Signs := Witness.signs
theorem separates : Witness.Separates := Witness.separates
theorem parts : Witness.Parts := Witness.parts
theorem closes : Witness.Closes := Witness.closes
theorem forges : Witness.Forges := Witness.forges
end Block.Late.Main
