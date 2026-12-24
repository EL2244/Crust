import RobustTables.Proof.Ahead.Bare.Eager
import RobustTables.Proof.Ahead.Bare.Moves
import RobustTables.Proof.Ahead.Bare.Keeps
import RobustTables.Proof.Ahead.Bare.Ends
import RobustTables.Proof.Ahead.Bare.Counts

/-! # Revealed items read no key and serve no attempt -/
namespace RobustTables

theorem bareStep : BareStep := Bare.bareStep_of Bare.eager Bare.moves Bare.keeps Bare.left Bare.right Bare.counts

end RobustTables
