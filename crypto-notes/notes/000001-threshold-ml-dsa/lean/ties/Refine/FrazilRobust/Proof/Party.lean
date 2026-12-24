import Refine.FrazilRobust.Proof.Party.Answer
/-! # The claims on a party -/
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)

theorem starting_holds [Ext] : Starting := Parties.starting
theorem answering_holds [Ext] : Answering := Parties.answering
theorem timers_holds [Ext] : Timers := Parties.timers

end Refine.FrazilRobust.Proof
