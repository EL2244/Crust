import MoulinUnaided.Requests.Tries.Proof.Played
import MoulinUnaided.Requests.Many.Main
/-! # The theorems on lists of attempts and many tries, on real messages -/
namespace MoulinUnaided.Requests.Tries.Main
theorem one : One := Tries.one
theorem to_scheme : ToScheme := toScheme Many.Main.translates Many.Main.ruled
theorem counts : Counted := counted
theorem secure : Secure := Tries.secure to_scheme Many.Main.secure
theorem figure : Figure := Tries.figure to_scheme Many.Main.to_core Many.Main.counts
theorem lattices : Lattices := lattices_le
theorem passes : Passes := Screen.passes
theorem echoes : Echoes := Tries.echoes
theorem room : Room := Tries.room
end MoulinUnaided.Requests.Tries.Main
