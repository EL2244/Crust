import Refine.MoulinHelped.Join.Read
import Refine.MoulinHelped.Join.Same
import Refine.MoulinHelped.Proof.All
import Refine.MoulinHelped.Witness.Wide
open Refine.Helped
namespace Refine.MoulinHelped

/-- The code answers as the game on bytes does behind the relay. -/
theorem same : Matches := matches_of party_all
/-- Each share that the code stores in the game reads. -/
theorem allRead : AllRead := allRead_of party_all
/-- Each ready batch refuses the start of the other role. -/
theorem oneRole : OneRole := oneRole_of party_all
/-- The premises of the bounds hold at full size. -/
theorem premisesAtFullSize : FullSizeMet := fullSizeMet
end Refine.MoulinHelped
