import RobustTables.Proof.Ahead.Real.Whole
import RobustTables.Proof.Ahead.Real.Salts

/-! # The real game is the caller in the third mode on tables -/
namespace RobustTables.Ahead

theorem real_of (k : Keeps) (r : Rematch) (f : Flat) : Real := RealGame.real_salts k (RealGame.salts_of r f)

end RobustTables.Ahead
