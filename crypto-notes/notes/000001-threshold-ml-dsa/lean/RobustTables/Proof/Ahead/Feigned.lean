import RobustTables.Proof.Ahead.Feigned.Join
import RobustTables.Proof.Ahead.Feigned.Salts
import RobustTables.Proof.Ahead.Feigned.Sem
import RobustTables.Proof.Ahead.Feigned.StepSame
import RobustTables.Proof.Ahead.Feigned.Holds
import RobustTables.Proof.Ahead.Feigned.Commit
import RobustTables.Proof.Ahead.Feigned.Audit
import RobustTables.Proof.Ahead.Feigned.Lock

/-! # The simulation in the middle game is the caller in the first mode -/
namespace RobustTables.Ahead
open Feigned

theorem feigned_of (k : Keeps) (r : Rematch) (f : Flat) (n : Nest) : Feigned :=
  feigned_steps k f n (salts_of r) sem stepSame (holds_of k) commits audits locks

end RobustTables.Ahead
