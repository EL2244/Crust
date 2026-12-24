import RobustTables.Proof.Luck.Whole
import RobustTables.Proof.Sound.Whole
import RobustTables.Proof.Ahead.Whole
import RobustTables.Proof.After
import RobustTables.Proof.Ends

/-! # Progress, and the count of attempts that are not clean -/
namespace RobustTables

theorem progress : Progress := progress_of (keysShut_of aheadStep afterStep) Sound.steady
theorem foulUnder : Luck.FoulUnder := foulUnder_of (keysShut_of aheadStep afterStep) Sound.steady
theorem fewFoul : FewFoul := Luck.fewFoul_of foulUnder

end RobustTables
