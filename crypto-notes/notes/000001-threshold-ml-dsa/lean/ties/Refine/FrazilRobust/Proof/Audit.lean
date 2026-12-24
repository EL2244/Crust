import Refine.FrazilRobust.Proof.Audit.Tests
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem sets_holds [Ext] : Sets := Values.sets
theorem openings_holds [Ext] : Openings := Values.openings
theorem blends_holds [Ext] : Blends := Values.blends
theorem answers_holds [Ext] : Answers := Values.answers
theorem tests_holds [Ext] : Tests := Values.tests
end Refine.FrazilRobust.Proof
