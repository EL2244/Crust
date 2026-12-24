import MoulinMajority.Adaptive.Counted.Proof.AidsAdd
import MoulinMajority.Adaptive.Counted.Proof.AidsBefore
import MoulinMajority.Adaptive.Counted.Proof.AidsFirst
/-! # The aids of a move are programs on the port of the book -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Safe Aid
variable {G : Setup} (k : Kit G)

theorem aided : Aided k := by
  refine ⟨⟨oraCode, .num 0, (ahead_made k).code, .comp .ask (.pair (.num 3) .id), dithers_made.code, (opening_made k).code, (adding_made k).code⟩, ?_,
    fun E β π _ δ φ _ => ⟨fun _ _ _ _ _ => ex_lift, fun _ _ => exLe (exPure Ev.blank) one_le_two, fun n _ => (ahead_made k).spec E β π δ φ n,
      fun _ _ h => exLe (ex_fresh (ev_id h)) (by simp only [aidCounts]; omega), dithers_made.spec G E δ β φ, (opening_made k).spec E β π δ φ,
      (adding_made k).spec E β π δ φ⟩⟩
  have := (inferInstance : Sized (ahead_made k).code _).out; have := (inferInstance : Sized dithers_made.code _).out
  have := (inferInstance : Sized (opening_made k).code _).out; have := (inferInstance : Sized (adding_made k).code _).out
  simp only [Codes.size, Code.size, Code.sizes, Nat.size_zero]; omega
end MoulinMajority.Adaptive.Code
