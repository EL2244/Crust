import HelpedWhiteout.Statement
import HelpedWhiteout.Proof.Rounded
import HelpedWhiteout.Proof.Grid
/-! # The top theorems on helped Whiteout -/
namespace HelpedWhiteout.Main
/-- Under the premise on disks, one ledger bounds the key. -/
theorem counts : Book.Counts Book.all := Book.counts
/-- Two batches share an honest maker, so either rule of an operator gives the premise. -/
theorem shares : Book.Shares Book.all := Book.shares
/-- True tags of all other makers show that a batch is dealt, and end a recovery. -/
theorem knows : Book.Knows Book.all ∧ Book.Caught Book.all := ⟨Book.knows, Book.caught⟩
/-- Pads, corrections and masks show only the sum. -/
theorem onlySums : OnlySums := HelpedWhiteout.onlySums
/-- Shares rebuild the key from the threshold on, and hide it below. -/
theorem sharing : Rebuilds ∧ Hides := ⟨rebuilds, hides⟩
/-- Early images and hints within the budget leave the key hidden under ML-DSA-65's MLWE. -/
theorem hidden : Nonces.Hidden := Nonces.hidden
/-- The honest parties' sessions are safe. -/
theorem sessions : Sessions.Bound := Sessions.bound
/-- The game is safe against each adversary whose oracle calls meet the gains. -/
theorem underGains : UnderGains := HelpedWhiteout.underGains
/-- The bound for classical adversaries. -/
theorem unforgeable : Unforgeable := HelpedWhiteout.unforgeable
/-- The game follows the machine of ledgers. -/
theorem follows : Follows := HelpedWhiteout.follows
/-- In a valid group, an operator's rule gives the premise of the win. -/
theorem operated : Operated := Plan.operated
/-- The reductions' calls are counted. -/
theorem hosts : Hosts := HelpedWhiteout.hosts
/-- The rows meet the premises. -/
theorem rows : Rows.RowsFit := Rows.rowsFit
/-- The bound in numbers. -/
theorem figures : Rows.Figures := Rows.figures_of unforgeable rows
/-- The bound for quantum adversaries. -/
theorem unforgeableQuantum : UnforgeableQuantum := unforgeableQuantum_of underGains
/-- The same in numbers. -/
theorem quantumFigures : Rows.QuantumFigures := Rows.quantumFigures_of unforgeableQuantum rows
/-- The reductions are quantum programs around a quantum adversary. -/
theorem solvers : Solvers := HelpedWhiteout.solvers
/-- The solver for the key may draw integers and keep one vector. -/
theorem onGrid : KeyOnGrid ∧ Rows.GridFigures := ⟨keyOnGrid, Rows.gridFigures⟩
/-- On rung 3, early images and hints leave the key hidden under MLWE with a rounded secret. -/
theorem roundedHidden : Rounded.Hidden := Rounded.hidden
/-- The bound on rung 3, for classical adversaries. -/
theorem roundedUnforgeable : Rounded.Unforgeable := Rounded.unforgeable
/-- The row on rung 3 meets the premises, and the bound in numbers. -/
theorem roundedFigures : Rounded.RowFits ∧ Rounded.Figures := ⟨Rounded.rowFits, Rounded.figures⟩
end HelpedWhiteout.Main
