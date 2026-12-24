import MoulinUnaided.Requests.Proof.Sides
import MoulinUnaided.Requests.Proof.GameCalls
import MoulinUnaided.Refused.Late.Main
/-! # The theorems on requests that list attempts, on real messages -/
namespace MoulinUnaided.Requests.Main
open Common.Channels

theorem draw_is_right : Right := fun _ _ _ _ ok => draw_right engine_gives ok
theorem translates : Translates := Requests.translates engine_gives
theorem to_scheme : ToScheme := toScheme crossed_keys named_readers engine_forgets apart_realizes (onBoard apart_same_calls)
  (asking apart_same_calls) engine_apart_compiles engine_gives translates
theorem counts : Counted := counted apart_same_calls engine_apart_moves
theorem solvers : Solvers := Requests.solvers crossed_solvers
theorem secure : Secure := Requests.secure to_scheme counts Refused.Late.lists_secure
theorem in_numbers : Figure := figure_of to_scheme counts Refused.Late.lists_secure real_numbers crossed_priced crossed_numbers
theorem lattices : Lattices := lattices_le
attribute [local irreducible] readGame in
theorem own_side : OwnSide := sides_fit named_readers engine_forgets
theorem encodes : Encodes := Requests.encodes
end MoulinUnaided.Requests.Main
