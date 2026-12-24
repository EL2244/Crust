import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
/-! `logged` on `pure`. -/
set_option linter.unusedSectionVars false
open ENNReal MeasureTheory
namespace Sylvanite.Final.Uc.Idl
open Model
open Sylvanite.Comp hiding pure

variable {Q A O F Leak : Type} [DecidableEq Q] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim}
  (P : Shape S C O F) {α : Type}
@[simp] theorem logged_pure' (a : α) (L : P.L) : P.logged (.pure a) L = .pure (a, L) := rfl
end Sylvanite.Final.Uc.Idl
