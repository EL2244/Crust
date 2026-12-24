import MoulinUnaided.Requests.Many.Proof.Top
import MoulinUnaided.Requests.Many.Proof.End
import MoulinUnaided.Joined.Main
/-! # The theorems on requests with lists under many keys -/
namespace MoulinUnaided.Requests.Many.Main
theorem to_core : Lists.Keys.ToCore := Lists.Keys.toCore_holds
theorem counts : Lists.Keys.Counted := Lists.Keys.counted
theorem secure : Lists.Keys.Secure := Lists.Keys.secure
theorem translates : Translates := Many.translates
theorem ruled : Ruled := fun _ _ _ _ _ ok => Many.ruled engine_gives ok
theorem one : One := fun _ _ _ _ => later_one
end MoulinUnaided.Requests.Many.Main
