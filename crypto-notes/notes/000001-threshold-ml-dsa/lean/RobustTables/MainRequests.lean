import RobustTables.Main
import RobustTables.Proof.Requests
import RobustTables.Proof.Coded.Requests

/-! # Robust Frazil: the calls of the forger, counted by requests -/
namespace RobustTables.MainRequests

attribute [local irreducible] Common.Law.Calls in
theorem requestCalls : RequestCalls := RobustTables.requestCalls
theorem byRequests : ByRequests := byRequests_of Main.toLattices Main.inNumbers
attribute [local irreducible] Common.Law.Calls in
theorem codedRequests : CodedRequests := RobustTables.codedRequests

end RobustTables.MainRequests
