import Orc.Point
import Orc.EnvDef
import Routines.Proof.Pack
import Routines.Proof.Sample
import Routines.Proof.Hint1
import Routines.Proof.Hint2
/-! The lemmas on hints, and one on conditionals. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf
open MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
open Classical
theorem ite_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a b : α} (h : p ↔ q) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (mt h.2 hp)]
end MlDsa.Code
