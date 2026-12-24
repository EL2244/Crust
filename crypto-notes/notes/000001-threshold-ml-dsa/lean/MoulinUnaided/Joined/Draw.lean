import MoulinUnaided.Statement.JoinedDraw
import MoulinUnaided.Joined.Main
/-! # The theorem on the written draw -/
namespace MoulinUnaided

theorem joined_draws_right : Joined.DrawsRight := fun _ _ _ _ n ok =>
  ⟨Joined.setup_ok ok, Joined.rules_ok n, Joined.draw_right engine_gives ok⟩
end MoulinUnaided
