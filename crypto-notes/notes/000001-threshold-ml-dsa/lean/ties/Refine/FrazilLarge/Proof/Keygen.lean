import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Proof.Keygen.Batches
import Refine.FrazilLarge.Proof.Keygen.Lists
import Refine.FrazilLarge.Proof.Keygen.Programs
import Refine.FrazilLarge.Proof.Keygen.Starts
import Refine.FrazilLarge.Proof.Keygen.Host
namespace Refine.FrazilLarge.Generation

theorem programs_holds : Programs := programs
theorem starts_holds : Starts := Starting.starts
theorem batches_holds : Batches := Small.batches
theorem lists_holds : Lists := Small.lists
theorem ends_holds : Ends := Starting.ends
theorem hosts_holds : Hosts := Hosting.hosts

end Refine.FrazilLarge.Generation
