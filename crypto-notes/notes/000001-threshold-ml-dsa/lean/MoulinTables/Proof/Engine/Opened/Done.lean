import MoulinTables.Proof.Engine.Opened.Whole
import MoulinTables.Proof.Engine.Opened.True
import MoulinTables.Proof.Engine.Opened.Late
import MoulinTables.Proof.Engine.Opened.Near
import MoulinTables.Proof.Engine.Opened.Order
import MoulinTables.Proof.Engine.Opened.Counts
import MoulinTables.Proof.Engine.Opened.Figures
import SeedEngine.Specified.Main

/-! # The streams of known seeds under an oracle: the claims, closed -/
namespace MoulinTables.Opened
theorem opens : Opens := opens_of trueForm lateForm hostsNear inOrder inCounts
theorem toLate : ToLate := toLate_of SeedEngine.Specified.wholeOracle opens
end MoulinTables.Opened
