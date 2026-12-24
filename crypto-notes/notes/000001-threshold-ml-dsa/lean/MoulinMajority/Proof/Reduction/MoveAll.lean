import Moulin.Proof.Chain.MoveLift
import Moulin.Proof.Chain.MoveTable
import MoulinMajority.Proof.Reduction.MoveStep
open Common.Hop
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common Shared.Gauss.Core
open Moulin.Proof.Chain.Move hiding Host worth fixed_single between after answer_congr worth_between worth_moved moment_move1 moment_omega moment_move2 moment_step mixed Kept kept_none kept_some kept
open MoulinMajority.Reduction.Move
open Common.Hop (Tools)
open scoped ENNReal

theorem moves_step (T : Tools) : Moves := fun C B a ha hb => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have t0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have t1 : 1 - 1 / a < 1 := sub_lt_self _ (by positivity)
  have p0 : 0 < psibar a := by linarith [one_le_psibar ha hb]
  let run (m : Form) := play (pure ((), [])) (answer (one C) (ideal C m)) (fun o l => verdict o (passing l)) B
  have key := lazy_power Ora.law (run .tested) (run .moved) (xp ((1 + C.resharings) * Real.log (psibar a) / a)) t0 t1 pairs
    (fun k ω => Ora.tie k.1 ω) (fun k _ _ e => by injection e) (fun k _ => point a k.2) (against a) fun g => by
      by_cases f : Fair a g
      · rw [fixed_single, fixed_single]
        exact ((worth_between B).trans (worth_moved T ha hb f B)).trans le_add_self
      · exact ((PMF.coe_le_one _ _).trans (unfair_cover f)).trans le_self_add
  replace key := key.trans (add_le_add_left (unfair_mean ha hb) _)
  have e0 : 0 ≤ eTable := (Real.exp_pos _).le
  rw [single, single, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans_eq ?_)
  rw [ENNReal.ofReal_add e0 (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg t0.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    Real.rpow_def_of_pos p0, ← mul_div_assoc, mul_comm (Real.log _)]
end MoulinMajority.Reduction
