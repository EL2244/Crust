import Refine.FrazilRobust.Proof.Lives.Party
import Refine.FrazilRobust.Proof.Lives.Office
namespace Refine.FrazilRobust.Proof
theorem lives_holds [frazil_robust.Ext] : Lives := Living.lives
theorem tasks_holds [frazil_robust.Ext] : Tasks := Tasks.tasks
end Refine.FrazilRobust.Proof
