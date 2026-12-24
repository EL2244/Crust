import RobustTables.Witness.Joined.Forms
import RobustTables.Witness.Joined.FormsView
import RobustTables.Witness.Joined.Gathers
import RobustTables.Witness.Joined.Bundles
import RobustTables.Witness.Joined.Met
import RobustTables.Witness.Joined.Records
import RobustTables.Witness.Joined.Allowed
import RobustTables.Witness.Joined.Wins
import RobustTables.Witness.Joined.Account
import RobustTables.Witness.Joined.PlayedAccount
import RobustTables.Witness.Joined.PlayedShown
import RobustTables.Witness.Joined.Limits
import RobustTables.Witness.Joined.Searches
import RobustTables.Witness.Joined.Cleared
import RobustTables.Witness.Joined.Bound
import RobustTables.Witness.Joined.Whole
import RobustTables.Witness.Joined.WholeRecords
import RobustTables.Witness.Joined.WholeBound
import RobustTables.Witness.Joined.WholeWins
import RobustTables.Witness.JoinedBlame

/-! # Joined accounts: all witnesses and controls

**Limits** of the files `Joined/*`. Those of `JoinedBlame/*` stand in `Statement/Joined/Blame`. No script goes on from a run to a signature, and no run with folds or beside a corrupt preparer is followed by a joined account. No script plays a batch, a run or an account in
the game on batches. There the account of a run is shown to be allowed on each record and to reach the act of proof from a stated state. The forgers that win ask for the key alone. The
one control on secrecy drops `x₀` on values. No control drops a mask of a level, the veil or the signature for joined accounts. The played script is not shown on the rings with bundles of
eight, its coordinator reads single elements, and an answer is not shown to clear the prover. The premises of `JoinedCleared` are met with no fold alone. -/
