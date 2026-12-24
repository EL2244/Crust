import MoulinMajority.Adaptive.Counted.Witness.Begun
import MoulinMajority.Adaptive.Counted.Witness.Idle
import MoulinMajority.Adaptive.Counted.Witness.Outside
import MoulinMajority.Adaptive.Counted.Witness.Reads
import MoulinMajority.Adaptive.Counted.Witness.Row
import MoulinMajority.Adaptive.Counted.Witness.ThiefPath
import MoulinMajority.Adaptive.Counted.Witness.Unread
import MoulinMajority.Adaptive.Counted.Witness.Walk
import MoulinMajority.Adaptive.Counted.Witness.Won
/-! # The claims on the front, and the witnesses for the counted claims -/
namespace MoulinMajority.Adaptive.Counted.Witness.Top
theorem begun : Front.Begun := Witness.begun
theorem shows_shares : Front.ShowsShares := Witness.shows_shares
theorem whole : Front.Whole := Witness.whole
theorem named : Front.Named := Witness.named
theorem reads : Front.Reads := Witness.reads
theorem written_apart : Front.WrittenApart := Witness.written_apart
theorem tail_lost : Front.TailLost := Witness.tail_lost
theorem unread : Front.Unread := Witness.unread
theorem met : Met := Witness.met
theorem slot : Slot := Witness.slot
theorem apart : Apart := Witness.apart
theorem sizes : Sizes := Witness.sizes
theorem sites : Sites := Witness.sites
theorem answers : Answers := Witness.answers
theorem lends : Lends := Witness.lends
theorem gives : Gives := Witness.gives
theorem writes : Writes := Witness.writes
theorem audit_reads : AuditReads := Witness.audit_reads
theorem tasks : Tasks := Witness.tasks
theorem wins : Wins := Witness.wins
theorem thief_reads : ThiefReads := Witness.thief_reads
theorem walk_fails : WalkFails := Witness.walk_fails
theorem walk_row : WalkRow := Witness.walk_row
theorem idle_fails : IdleFails := Witness.idle_fails
theorem all_follow : AllFollow := Witness.all_follow
theorem outside : Outside := Witness.outside
theorem draw_fails : DrawFails := Witness.draw_fails
theorem unpriced : Unpriced := Witness.unpriced
end MoulinMajority.Adaptive.Counted.Witness.Top
