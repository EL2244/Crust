import Freshet.Dealing.Proof.Agree
import Freshet.Dealing.Proof.Apart
import Freshet.Dealing.Proof.Packed
import Freshet.Dealing.Proof.Tests
import Freshet.Dealing.Proof.Rows
import Freshet.Dealing.Proof.KeysAgree
import Freshet.Dealing.Proof.OneFinal
/-! # Freshet's preparation against a corrupt coordinator: the theorems -/
namespace Freshet.Dealing.Main

theorem agree : Agree := Dealing.agree
theorem layout : Layout := Dealing.layout
theorem apart : Apart := Dealing.apart_holds
theorem honestPasses : HonestPasses := Dealing.honestPasses
theorem catchesRows : CatchesRows := Dealing.catchesRows
theorem rowsConsistent : RowsConsistent := Dealing.rowsConsistent
theorem packedFits : PackedFits := Dealing.packedFits
theorem keyValue : KeyValue := Dealing.keyValue
theorem keysAgree : KeysAgree := Dealing.keysAgree
theorem oneFinal : OneFinal := Dealing.oneFinal
theorem readsBack : Names.ReadsBack := Names.readsBack

end Freshet.Dealing.Main
