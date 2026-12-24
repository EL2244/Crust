import Block.Main
import Block.Proof.Tossed.Ideal
import Block.Proof.Tossed.Top
/-! # The theorems on blocks whose coin is a toss by hash commitments -/
namespace Block.Tossed.Main

theorem to_trusted : ToTrusted := toTrusted_of ideal
theorem secure : Lines := lines_of to_trusted Block.secure Block.secure_wide
theorem added_term : Small := small
theorem in_numbers : Figure := figure_of to_trusted Block.in_numbers

end Block.Tossed.Main
