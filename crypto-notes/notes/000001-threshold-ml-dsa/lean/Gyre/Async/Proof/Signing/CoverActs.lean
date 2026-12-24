import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Signing.CoverLoc
set_option linter.unusedSectionVars false
namespace Gyre.Async.Base.Cover
open Filter Gyre.Async Gyre.Async.Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {T α β : Type} {l : Filter T} {t₀ : T}
theorem Loc.res {f : T → List (Fact P A)} (h : Loc l t₀ f) : Loc l t₀ fun t => some ({ facts := f t } : Res P A) :=
  h.comp fun fs => some ({ facts := fs } : Res P A)
theorem find?_congr {p q : α → Bool} : ∀ {L : List α}, (∀ a ∈ L, p a = q a) → L.find? p = L.find? q
  | [], _ => rfl
  | a :: L, e => by
    rw [List.find?_cons, List.find?_cons, e a (by simp), find?_congr fun b hb => e b (by simp [hb])]

end Gyre.Async.Base.Cover
