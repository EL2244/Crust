import Freshet.Dealing.Proof.Simulates
import Freshet.Dealing.Proof.BadStep
import Freshet.Dealing.Proof.Counts
import Freshet.Dealing.Proof.Joined
import Freshet.Dealing.Proof.Showing
import Freshet.Dealing.Proof.Unnumbered
import Freshet.Dealing.Proof.Carries
import Freshet.Dealing.Proof.CostsEuf
import Freshet.Dealing.Proof.CostsViews
import Freshet.Dealing.Proof.CostsSolvers
import Freshet.Dealing.Proof.CostsFinite
import Freshet.Proof.Core.Answer
import Freshet.Proof.Late.Top
import Freshet.Proof.Views.Main
/-! # Freshet: the preparation and the views, joined: the theorems

The first four forgery theorems rest on the first three theorems, the views game's reduction to the core (`Views.Reduces`) and
one of the core's two bounds (`Core.BoundAnswer`, `Core.Late.Bound`). The next three theorems carry both forms to tables whose
entries name no session (`Dealing.Statement.Unnumbered`). Three more say what the reduction to the views carries besides a
forgery (`Dealing.Statement.Carries`). The last six count calls and sizes (`Dealing.Statement.Costs`). -/
namespace Freshet.Dealing.Joint

theorem simulates : Simulates := simulates_of_bad badStep
theorem counts : Counts := Dealing.counts
theorem showingReduces : Showing.Reduces := Showing.reduces
theorem unforgeable : Unforgeable := unforgeable_of simulates counts Views.reduces_holds Core.Games.boundAnswer
theorem showingUnforgeable : Showing.Unforgeable := Showing.unforgeable_of unforgeable
theorem unforgeableLate : UnforgeableLate := unforgeableLate_of simulates counts Views.reduces_holds Core.Late.bound_core
theorem showingUnforgeableLate : Showing.UnforgeableLate := Showing.unforgeableLate_of unforgeableLate
theorem unnumberedReduces : Unnumbered.Reduces := Unnumbered.reduces
theorem unnumberedUnforgeable : Unnumbered.Unforgeable := Unnumbered.unforgeable_of showingUnforgeable
theorem unnumberedUnforgeableLate : Unnumbered.UnforgeableLate := Unnumbered.unforgeableLate_of showingUnforgeableLate
theorem votesCarry : VotesCarry := votesCarry_of badStep
theorem restCarries : RestCarries := restCarries_of badStep
theorem passCarries : PassCarries := passCarries_of badStep
theorem moveCalls : MoveCalls := Dealing.moveCalls
theorem eufCounts : EufCounts := Dealing.eufCounts
theorem viewsMoves : ViewsMoves := Dealing.viewsMoves
theorem solverCalls : SolverCalls := Dealing.solverCalls
theorem lateCalls : LateCalls := Dealing.lateCalls
theorem finiteData : FiniteData := Dealing.finiteData

end Freshet.Dealing.Joint
