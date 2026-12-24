import Model.PE.Join
import Model.PE.FactsMain
import Model.PE.SoundMain
import Model.PE.CoreMain
import Model.PE.KeygenMain
import Model.PE.LawMain
namespace E2E
open E2E.PE

theorem hopEB : StmtEB := hopEB_void
theorem hopEK : StmtEK := hopEK_of (fun _ h k p => haveI : Plain _ := .of_ok h p; sound h k) (fun _ h k p => haveI : Plain _ := .of_ok h p; replay h k)
  lazy_ideal (fun _ h k p => haveI : Plain _ := .of_ok h p; coreSpec h k) moveK lawK

end E2E
