import Shamir.Spec.Counters
import Rep3.EndToEnd.Counters
/-! The theorems of `Shamir/Spec/Counters.lean`. -/
namespace Faest.Shamir.E2E
open Prog hiding pure bind
open Rep3 (withHash)

theorem noCallFails : NoCallFails := fun D h owner q s => All.always <| by
  cases q with
  | sign msg rho =>
    cases owner with
    | none => rfl
    | some o => exact (sign'_found h ..).withHash
  | round2 ses i msg a mac =>
    simp only [Scenario.parties]
    split
    · rfl
    · refine all_bind.2 (all_of_forall (fun coins => ?_) _)
      split
      · rfl
      · next pk ch2 _ _ =>
        have := (challenge_found h ch2 a (withHash D.H (D.C.digest pk msg))).withHash
        revert this
        show _ → Group.Reply.isNoCounter _ = false
        cases withHash D.H (D.C.challenge ..) <;> first | exact fun _ => rfl | nofun
  | _ => exact all_of_forall (fun _ => rfl) _

theorem callsFailWithoutCounter : CallsFailWithoutCounter := fun D s msg =>
  ⟨fun owner ses i pk ch2 a m e h => All.always <| by
    simp only [Scenario.parties, e]
    refine all_bind.2 (all_of_forall (fun coins => ?_) _)
    split
    · exact .inl rfl
    · rw [challenge_none h]; exact .inr rfl, fun _ _ => rfl⟩

end Faest.Shamir.E2E
