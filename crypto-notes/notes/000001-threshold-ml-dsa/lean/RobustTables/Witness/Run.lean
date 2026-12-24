import RobustTables.Witness.Run.Rarely
import RobustTables.Witness.Run.NoWord
import RobustTables.Witness.Run.NoFold
import RobustTables.Witness.Run.NoBlind
import RobustTables.Witness.Run.Beside

/-! # Witnesses and controls for the run for `u`

`Met` meets the premises among 4 and among 25 holders. `Values` and `Played` show that true replies pass, on values and in the game. `Known` shows that a
corrupt preparer forms its messages and its entry from named values, and `Beside` plays a run with no fold beside such preparers. `Played`, `NoTally`,
`NoWord` and `Rarely` drop one rule each in a copy of the game, `NoBlind` sets the hidden pieces of the blinds to zero, and `NoFold` drops one premise on
values. No control drops a mask of a level or `x₀`, and no run with folds is played beside a corrupt preparer. -/
