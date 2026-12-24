import Refine.FrazilRobust.Witness.Entered.Party
namespace Refine.FrazilRobust.Proof
theorem entered_holds [frazil_robust.Ext] : Entered := fun _ out _ hp _ hs h32 h =>
  ⟨Entering.entered out hp hs h32 h, Served.served_entered out hp hs h⟩
end Refine.FrazilRobust.Proof
