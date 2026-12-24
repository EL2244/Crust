import Block.Requests.Joined.Proof.Top
/-! # The theorems on requests that list attempts, on the lattice engine -/
namespace Block.Listed.Main

theorem draw_is_right : Right := right Joined.engine_gives
theorem toss_is_coin : Tosses := tosses
theorem translates : Translates := Listed.translates
theorem to_scheme : ToScheme := toScheme Joined.engine_gives Joined.layouts_fit toss_is_coin translates
theorem counts : Counted := counted
theorem secure : Lines := lines to_scheme
theorem in_numbers : Figure := figure to_scheme
end Block.Listed.Main
