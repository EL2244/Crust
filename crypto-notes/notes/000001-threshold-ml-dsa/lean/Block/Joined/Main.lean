import Block.Joined.Proof.Placing.Rule
import Block.Joined.Proof.Names.Run
import Block.Joined.Proof.Names.Counts
import Block.Joined.Proof.Given.Adds
import Block.Joined.Proof.Game.Top
import Block.Joined.Proof.Game.Counts
import Block.Joined.Proof.Game.Figure
import Block.Joined.Proof.Toss.Top
import Block.Main
/-! # The theorems on blocks on the lattice engine -/
namespace Block.Joined

theorem block_gives : Box.BlockGives := Box.blockGives
theorem placing_ok : Layout.PlacingOk := Placing.placingOk
theorem placing_ruled : Layout.Ruled := Placing.ruled
theorem lists_agree : Layout.ListsAgree := Placing.listsAgree
theorem table_counts : Layout.Counts := Names.counts
theorem layouts_fit : Layout.LayoutsFit := Names.layoutsFit placing_ok
theorem block_on_engine : Join.BlockOnEngine := Names.blockOnEngine
theorem engine_gives : Gives := gives placing_ok
theorem draw_is_right : Right := right engine_gives
theorem shares_add_up : AddsUp := addsUp
theorem toss_is_coin : Tosses := tosses
theorem joined_translates : Translates := translates
theorem joined_to_scheme : ToScheme := toScheme engine_gives layouts_fit toss_is_coin joined_translates
theorem joined_to_signer : ToSigner := toSigner joined_to_scheme online
theorem joined_counts : Counted := counted
theorem joined_secure : Lines := lines joined_to_scheme Block.secure secure_wide
theorem parameter_sets : Sets := sets
theorem small_terms : Small := small
theorem joined_numbers : Figure := figure joined_to_scheme in_numbers
end Block.Joined
