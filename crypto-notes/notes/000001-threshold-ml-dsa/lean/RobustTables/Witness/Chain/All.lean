import RobustTables.Witness.Chain.Numbers
import RobustTables.Witness.Chain.Bound
import RobustTables.Witness.Chain.Limits
import RobustTables.Witness.Chain.WholeWins
import RobustTables.Witness.Chain.Played
import RobustTables.Witness.Whole.Deeds
import RobustTables.Witness.Whole.Bound

/-! # Batches with the run for `u`, and with accounts, signatures and pair keys too: all witnesses

**Limits.** The played run has no corrupt party and ends at the pass. No run goes on to Commit, an audit, an account, an answer, a signed sketch or a signature. If the check folds, its end
also holds where a coin has met a node, and this chance is not bounded. The forgers that win ask for the key and touch no batch. No control wins by two passes with different sets, drops
the tally, the set `K`, a veil or a signature in the joined games, or shows harm from false points of `û`. The premises are also met by rules that read no request or no reply, by a scheme
that accepts nothing and at `many = 0`. The caps of `2^18` rows and 13 levels are not those of specs/exact-robust.md. The frame is that of the witnesses for batches, which is not cheap. -/
