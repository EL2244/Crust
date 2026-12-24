import Graupel.Proof.TwoWeightsWit
import Graupel.Proof.WeightsWitCut
namespace Graupel.Proof.Two.Weights
export Graupel.Proof.Weights (Holds Rare Setup mass mass_pos)
end Graupel.Proof.Two.Weights
namespace Graupel.Proof.Two.Weights.Wit
export Graupel.Proof.Weights.Wit (chance_cut cutServe early entry half holds_one rare_of reads run run_moment run_ora run_peek share_one twice two)
end Graupel.Proof.Two.Weights.Wit
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Two.Weights.Wit
open Classical Function Common Graupel.Proof.Hops.Tool
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Hide (Ends worth_sure worth_ret worth_draw worth_new still_new chance_alike reading)
open scoped ENNReal
variable {S : Setup}

theorem controls : Controls := fun d => by
  have r (y : Drawn) : Rare text fun _ => {y} := rare_of ((share_one (S := text) y).trans_le one_rare)
  have m : (2 : ℝ) ^ 22 * mass ≤ 1 / 8 := by rw [mass]; norm_num
  have m' : 0 < mass := mass_pos
  have := eps_le
  refine ⟨⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩,
    ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, ?_, ?_⟩,
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩,
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩⟩
  any_goals (push_cast; linarith)
  all_goals rw [chance_cut, worth_sure fun g => ?_, ENNReal.toReal_one]
  · rw [reads, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, r, .inl rfl⟩]
    exact fun u _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Weights.Wit.Kept.after, holds_one]
  · rw [early, run_peek, if_pos rfl]
    intro u _
    beta_reduce
    rw [run_ora, Ends, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, fun _ => r _, .inr fun _ _ _ => rfl⟩]
    exact fun w _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Weights.Wit.Kept.after, holds_one]
  · rw [entry, run_ora, Ends, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, fun _ => r _, .inr fun _ _ _ => rfl⟩]
    exact fun w _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Weights.Wit.Kept.after]
  · rw [twice, run_moment, if_pos ⟨.inl rfl, by simp, fun _ => rare_of (half true), .inr fun _ _ _ => rfl⟩]
    intro u _
    beta_reduce
    rw [run_moment, if_pos ⟨.inl rfl, by simp [Weights.Wit.Kept.after], fun _ => rare_of (half false), .inr fun _ _ _ => rfl⟩]
    intro w _
    simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Weights.Wit.Kept.after, Holds, two]
    exact (Bool.eq_false_or_eq_true _).symm
theorem witnesses : Witnesses := ⟨tight, earlier_held, guess_held, controls, eps_pos⟩
end Graupel.Proof.Two.Weights.Wit
