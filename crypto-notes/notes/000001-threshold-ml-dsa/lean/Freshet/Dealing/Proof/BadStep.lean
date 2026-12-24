import Freshet.Dealing.Proof.Bad
import Freshet.Dealing.Proof.Hidden
import Freshet.Dealing.Proof.LazyCalls
import Freshet.Dealing.Proof.LazyRows
import Freshet.Dealing.Proof.TablesRun
/-! # The bad events are rare

`BadStep` from its four parts: hidden values (`hiddenRare`), links' salts (`saltRare`), false rows of corrupt base dealers
in the lazy run (`lazyRows`) and the 64-byte events of the own commitment table (`Tables.tablesRare`). -/
namespace Freshet.Dealing

theorem badStep : BadStep := badStep_of hiddenRare saltRare lazyRows Tables.tablesRare

end Freshet.Dealing
