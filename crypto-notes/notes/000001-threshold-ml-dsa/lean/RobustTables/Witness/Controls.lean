import RobustTables.Witness.Controls.AuditKept
import RobustTables.Witness.Controls.Sets
import RobustTables.Witness.Controls.Tally
import RobustTables.Witness.Controls.Single
import RobustTables.Witness.Controls.Told
import RobustTables.Witness.Controls.Points
import RobustTables.Witness.Controls.Response
import RobustTables.Witness.Controls.Chain
import RobustTables.Witness.Controls.Held
import RobustTables.Witness.Controls.LabelMet
import RobustTables.Witness.Controls.Mask
import RobustTables.Witness.Controls.Salt
import RobustTables.Witness.Controls.Spoil
import RobustTables.Witness.Controls.Forged
import RobustTables.Witness.Controls.OfficeLate
import RobustTables.Witness.Controls.OfficeKeys

/-! # Controls

Each control drops one rule from a copy of the moves (`Controls/Rules`), and shows under fixed oracles that a secret value shows, that the key of an honest pair
opens, or, for the salt, that a guess can be tested. Each also says what the true rule gives, in the same theorem or beside it. `Controls/Met` shows that the common premises can be met. Nine of the played controls have one
holder, with no pad, share or cheater. The rules on one root, Commit once, one answer in (A2), forms and a height with a sent body have no control.
In `Controls/Forged` two copies lose the forgery game itself, beside random oracles. `Controls/OfficeLate` and `Controls/OfficeKeys` drop a test of the coordinator. -/
