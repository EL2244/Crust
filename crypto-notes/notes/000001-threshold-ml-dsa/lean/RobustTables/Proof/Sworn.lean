import RobustTables.Proof.Sworn.Join
import RobustTables.Proof.Sworn.Real
import RobustTables.Proof.Sworn.Feigned
import RobustTables.Proof.Sworn.Tables
import RobustTables.Proof.Sworn.Guesses
import RobustTables.Proof.Sworn.Clashes
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide
import RobustTables.Proof.Sworn.OnMove
import RobustTables.Proof.Sworn.OnProve
import RobustTables.Proof.Sworn.OnAnswer
import RobustTables.Proof.Sworn.OnSign
import RobustTables.Proof.Sworn.OnPoint
import RobustTables.Proof.Sworn.Signs
import RobustTables.Proof.Sworn.Lattices
import RobustTables.Proof.Lattices
import RobustTables.Proof.Ahead.Whole
import RobustTables.Proof.Ahead.Bare
import RobustTables.Proof.Ahead.Joins
import RobustTables.Proof.After
import RobustTables.Proof.Ends

/-! # Accounts, signatures and pair keys: the claims -/
namespace RobustTables
open Sworn

theorem rowsExact : RowsExact := rowsExact_of rowKey rowWide
theorem Sworn.logs : Logs := logs_of real feigned early tables clashes guesses Sworn.keeps onMove onSmall onProve onAnswer onSign onPoint
theorem swornSim : SwornSim := swornSim_of logs counts
theorem swornStep : SwornStep := swornStep_of logs counts
theorem swornNumbers : SwornNumbers := swornNumbers_of swornStep (inNumbers_of aheadStep afterStep noiseStep lowerStep bareStep)
theorem swornSigns : SwornSigns := signatures
theorem swornLattices : SwornLattices := swornLattices_of swornStep (toLattices_of (reduces_of aheadStep afterStep noiseStep lowerStep bareStep))

end RobustTables
