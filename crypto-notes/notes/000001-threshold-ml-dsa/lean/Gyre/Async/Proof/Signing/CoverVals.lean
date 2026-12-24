import Gyre.Async.Proof.Signing.CoverLoc
import Gyre.Async.Statement.Model.Values
set_option linter.unusedSectionVars false
namespace Gyre.Async.Base.Cover
open Filter Gyre.Async Gyre.Async.Ctx

variable {T α β : Type} {l : Filter T} {t₀ : T}

theorem Loc.flatMap {f : T → α → List β} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) :
    Loc l t₀ fun t => L.flatMap (f t) := (Loc.map (L := L) h).comp List.flatten

end Gyre.Async.Base.Cover
