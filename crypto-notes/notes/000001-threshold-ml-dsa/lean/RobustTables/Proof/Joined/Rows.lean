import RobustTables.Proof.Joined.RowsTrue
import RobustTables.Proof.Joined.RowsBeside

/-! # The joined account of a run: the claims on its rows -/
namespace RobustTables

theorem Knots.rowsAny : Knots.RowsAny := Knots.rowsAny_of Knots.besideKey_sum
theorem joinedRunRows : JoinedRunRows := Knots.joinedRunRows_of Knots.besideKey_sum
theorem joinedFollows : JoinedFollows := Knots.joinedFollows_of Knots.besideKey_sum
theorem joinedRule : JoinedRule := Knots.joinedRule_of joinedFollows

end RobustTables
