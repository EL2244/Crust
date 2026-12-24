import Model.PP.Join
import Model.PP.FactsMain
import Model.PP.SoundMain
import Model.PP.CoreMain
import Model.PP.ValMain
import Model.PP.BatchMain
namespace E2E
open E2E.PP

theorem hopEP : StmtEP := hopEP_of (fun _ => sound) (fun _ => replay) (fun _ => coreSpec) (fun _ => valSpec) fun _ => move

end E2E
