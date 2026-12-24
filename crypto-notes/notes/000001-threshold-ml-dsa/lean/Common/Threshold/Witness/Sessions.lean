import Common.Threshold.Proof.Sessions
import Common.Threshold.Proof.SessionsLive
/-! # The goals of one signing session and the relay decide written plays

Each clause of the positive goal, of a stall, of an unexplained abort, of framing and of the relay's rule changes the verdict on
some play at two of three with one corrupt party. -/
namespace Common.Threshold.Witness
theorem delivery_reads_the_request : Sessions.Delivered := Sessions.delivered
theorem reaching_reads_the_error : Sessions.Half := Sessions.half
theorem delivery_needs_a_live_session : Sessions.NotLive := Sessions.not_live
theorem sessions_stay_live : Sessions.StaysLive := Sessions.stays_live
theorem stall_is_read_in_time : Sessions.Stalls := Sessions.stalls
theorem blame_explains_in_time : Sessions.Explains := Sessions.explains
theorem framing_counts_beside_corrupt : Sessions.Frames := Sessions.frames
theorem side_conditions_are_needed : Sessions.SideConditions := Sessions.side_conditions
theorem fallen_party_counts : Sessions.Fallen := Sessions.fallen
theorem faithful_wire_names_senders : Sessions.Faithful := Sessions.faithful
theorem relay_carries : Sessions.Carries := Sessions.carries
theorem relay_ticks : Sessions.Ticks := Sessions.ticks
end Common.Threshold.Witness
