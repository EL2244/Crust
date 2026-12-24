import Rep3.Spec.RequestPins
import Rep3.EndToEnd.Callers
/-! The theorems of `Spec/RequestPins.lean`. -/
namespace Faest.Rep3.E2E.Pins
open Prog hiding pure bind
open Thr.Once

theorem movesPassOn : MovesPassOn := fun D owner s job => by
  refine ⟨fun v => ⟨rfl, fun i => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun i ident h => ?_, fun b nonce i ident pk share started h k => ?_⟩
  · simp only [outputs, shown]; cases v.status i <;> exact ⟨rfl, rfl⟩
  · simp only [Scenario.parties]; rw [ite_eq_right (by simp [h])]; rfl
  · simp only [Scenario.parties, h, k]; rfl

theorem instancesAreReal : InstancesAreReal := fun D ⟨job, a, pk⟩ nets => always_of_all <| by
  cases a <;> first | exact ⟨(0, 0), rfl⟩ | exact all_then fun _ => all_then fun _ => ⟨_, rfl⟩

theorem signersAnswer : SignersAnswer := fun D owner s ses i pk share r pub msg => by
  refine ⟨fun one le h => ?_, fun hi hx hh ho hp => ?_⟩
  · unfold Scenario.starting
    dsimp only
    rw [ite_eq_left ⟨one, by split <;> simp [le], by cases e : D.helper <;> simp_all⟩]; rfl
  have ready : D.ready owner s ses i = some (pk, pub.ch2) := by simp [Scenario.ready, hi, hx, hh, ho, hp]
  refine ⟨fun Q key hQ hq => always_of_all ?_, fun a m => ?_⟩
  · simp only [Scenario.parties, ready, bind_eq, pure_eq]
    rw [ite_eq_right (by simpa [hq, Group.members] using hQ)]
    exact all_then fun _ => all_then fun _ => ⟨rfl, rfl⟩
  · simp only [Scenario.parties, ready, bind_eq, pure_eq]
    refine congrArg _ (funext fun _ => ?_)
    split <;> rfl

theorem requestsArePriced : RequestsArePriced :=
  ⟨fun D M strong A qr η => by simp only [Scenario.bound, Rat.natCast_add, Nat.add_zero]; grind, fun x => by unfold Adaptive.overGuesses; grind⟩

end Faest.Rep3.E2E.Pins
