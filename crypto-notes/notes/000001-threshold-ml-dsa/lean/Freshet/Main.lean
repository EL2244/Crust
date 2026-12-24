import Freshet.Proof.Decode
import Freshet.Proof.Law
import Freshet.Proof.Fibre
import Freshet.Proof.Span
import Freshet.Proof.Tables
import Freshet.Proof.Bounds
import Freshet.Proof.LockCost
import Freshet.Proof.Rows
import Freshet.Proof.RowsBudget
import Freshet.Proof.RowsImage
import Freshet.Proof.BoundsMore
import Freshet.Proof.Chernoff
import Freshet.Proof.Judged
import Freshet.Proof.Core.Final
import Freshet.Proof.Core.Answer
import Freshet.Proof.Late.Top
import Freshet.Proof.Late.Calls
import Freshet.Proof.RowsRaw
import Freshet.Proof.Views.Main
/-! # Freshet, a finalization that is one stock signature from two locks: the theorems -/
namespace Freshet

namespace Locks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {Party : Type} [Fintype Party] [DecidableEq Party]
theorem rowsAtBase : RowsAtBase (F := F) (Party := Party) := rowsAtBase_core
theorem rowDecodes : RowDecodes (F := F) (Party := Party) := rowDecodes_core
theorem dealtLaw : DealtLaw (F := F) (Party := Party) := dealtLaw_core
theorem fibre : Fibre (F := F) (Party := Party) := fibre_core
theorem oneFull : OneFull (Party := Party) := oneFull_core
theorem oneTable : OneTable (Party := Party) := oneTable_core
theorem oneNonce : OneNonce := oneNonce_core
theorem certifiedSalt : CertifiedSalt (F := F) (Party := Party) := certifiedSalt_core
theorem keyHidden : KeyHidden (F := F) := keyHidden_core
end Locks

namespace Bounds
theorem linearRelease : LinearRelease := linearRelease_core
theorem lockCost : LockCost := lockCost_core
end Bounds

namespace Rows
theorem rowsFit : RowsFit := rowsFit_core
theorem rowsBudget : RowsBudget := rowsBudget_core
theorem rowsImageNear : RowsImageNear := rowsImageNear_core
theorem rowsRawNear : RowsRawNear := rowsRawNear_core
theorem rowsLate : RowsLate := rowsLate_of Core.Late.bound_core
end Rows

namespace Core
theorem boundBind : BoundBind := Games.boundBind
theorem boundAnswer : BoundAnswer := Games.boundAnswer
theorem Late.bound : Late.Bound := Late.bound_core
theorem Late.calls : Late.Calls := Late.calls_core
end Core

namespace Views
theorem reduces : Reduces := reduces_holds
theorem reducesNotarize : ReducesNotarize := reducesNotarize_holds
theorem unforgeable : Unforgeable := unforgeable_of_core Core.Games.boundAnswer
theorem unforgeableNotarize : UnforgeableNotarize := unforgeableNotarize_of_core Core.Games.boundBind
end Views

namespace BoundsMore
theorem twoAnswers : TwoAnswers := twoAnswers_core
theorem forkCount : ForkCount := forkCount_core
theorem forkMarkov : ForkMarkov := forkMarkov_core
theorem viewsChernoff : ViewsChernoff := viewsChernoff_core
theorem forkViews : ForkViews := forkViews_core
theorem nonceCount : NonceCount := nonceCount_core
end BoundsMore

namespace Judged
theorem judgedAlone : Claim := judgedAlone_core
end Judged

end Freshet
