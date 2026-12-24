import Refine.Serac.Proof.Printed
import Refine.Serac.Proof.Calls
/-! # The rows and the bound on messages, and the calls after the message -/
namespace Refine.Serac.Main
theorem instances : Instances := Proof.instances_holds
theorem bounded : Bounded := Proof.bounded_holds
theorem onPrinted : OnPrinted := Proof.onPrinted_holds
theorem called : Called := Proof.called_holds
theorem distinct : Distinct := Proof.distinct_holds
end Refine.Serac.Main
