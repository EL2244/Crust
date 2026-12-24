import RobustTables.Proof.Blame.BudgetJoin
import RobustTables.Proof.Blame.BudgetLogged
import RobustTables.Proof.Sound.Whole
import RobustTables.Proof.Ahead.Whole
import RobustTables.Proof.After
import RobustTables.Proof.Ends

/-! # Progress on the runs that keep within the counts -/
namespace RobustTables.Blame
open Sound

theorem budget : Budget := budget_of (keysShut_of aheadStep afterStep) copy steady timely twice keeps keepsNet loggedAt

end RobustTables.Blame
