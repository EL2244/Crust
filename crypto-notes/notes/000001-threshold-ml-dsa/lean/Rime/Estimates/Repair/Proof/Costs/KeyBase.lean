import Rime.Estimates.Proof.Costs.KeyBase
import Rime.Estimates.Repair.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Still.Keygen
section
export Rime.Estimates.Costs (Weighs Weighs.mono Weighs.bind Weighs.map weighs_call weighs_of_calls Weighs.via spends_weighed)
export Rime.Estimates.Costs (spends_none)
end
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
export Rime.Estimates.Costs (width_small)
theorem weight_le {k : ℕ} (h : k ≤ 8 * G.width + 80) (y : Still.Keygen.Op T) : weight k y ≤ 8 * G.width + 80 := by
  unfold weight; split <;> omega
theorem act_own_one (s : Box' T) (i x) : CostO (act C' ld 13 s (.own i x)) 1 := by
  cases x <;> rw [act]
  · exact costO_bind (n := 0) (costO_pure _) fun _ => costO_map _ (cost_up (cost_cell _))
  all_goals exact costO_bind (n := 0) (m := 1) (cost_must _) fun _ =>
    costO_bind (n := 0) (m := 1) (costO_pure _) fun _ => costO_map _ (cost_up (cost_cell _))
theorem refuse_calls (s : Box' T) (x : Still.Keygen.Op T) {n : ℕ} (h : CostO (act C' ld 13 s x) n) : Cost (refuse C' ld 13 s x) n :=
  (cost_ite (cost_pure _) (cost_map _ h)).le (by omega)
theorem finish_calls (y : Still.Keygen.Op T) (t : Last T) : Law.Calls (every Dealt.Call.isOra) (finish C' ld y t) (weight (width G) y) := by
  have l := n_le (G := G)
  cases y <;> simp only [finish]
  case pub z =>
    refine Law.calls_map.2 ?_
    cases z
    case s x => exact calls_one _
    case f y => exact calls_one _
    all_goals exact Shape.side_calls (ask_plain ..).calls
  case showSi l' =>
    split
    · refine calls_le (Shape.side_calls (calls_one _)) (fun _ => calls_add (m := 0) (Shape.side_calls (calls_each (n := 1) fun j => ?_))
        fun _ => calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ => trivial) (by simp only [weight]; omega)
      cases l' j; exacts [trivial, Law.calls_map.2 (calls_one _)]
    · trivial
  case tries => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case load => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case name => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case request => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case quit => exact Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ (costO_failure.le (Nat.zero_le _))))
  case own => exact Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ (act_own_one ..)))
  all_goals exact Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ (act_light (h := rfl) ..)))
theorem tested_weighed : Weighed Bound.tested :=
  ⟨fun G => by have := width_small (G := G); show 1 ≤ width G ∧ width G ≤ _; omega, fun _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ => finish_calls, fun _ _ _ _ _ _ => trivial⟩
end Rime.Estimates.Repair.Costs
