import Sylvanite.Witness.Live
import Sylvanite.Witness.LiveSuites
/-! Blind keeps key, tag and inputs in the state. -/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Model Final.Scheme Final.Setting Suite Seeding Bridge Consts Hash Params Suites
open Function (partialInv)
open Sylvanite.Comp hiding pure

theorem always_blindN {S : Suite} (Z : Seeding S) (ck t xs rnd) : Always
    (fun o => ∀ a ∈ o.2, a.2.kid = ck.kid ∧ a.2.tag = t ∧ a.2.inputs = xs) (Z.blindN ck t xs rnd) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  refine (any _).bind fun ts _ => Always.subst ((any _).bind fun r _ => ?_) _
  split; swap; · exact nofun
  refine (any _).bind fun x _ => ?_
  split_ifs; · exact nofun
  refine Always.subst ?_ _
  generalize List.ofFn ts = l
  induction l with
  | nil => exact nofun
  | cons a l ih =>
    refine Always.bind (P := fun o => ∀ a ∈ o, a.2.kid = ck.kid ∧ a.2.tag = t ∧ a.2.inputs = xs) ?_
      fun o ho => ?_
    · unfold Seeding.blindAttempt
      dsimp only
      split; swap; · exact nofun
      split; swap; · exact nofun
      refine (any _).bind fun o _ => ?_
      split; swap; · exact nofun
      split_ifs; swap; · exact nofun
      rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    · cases o; exacts [ih.map fun _ => id, ho]

end Sylvanite.Witness
