import MoulinTables.Statement.Published
import MoulinCores.Proof.Counts
import Common.Ladder.Main
import Common.Ladder.OnSupport.Main

/-! # The step to the published form of SelfTargetMSIS -/
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinTables
open Common Common.KeyOnly Common.Ladder
open MoulinCores (Costs costs_iff)

theorem toPublished : ToPublished := by
  refine ⟨fun B n hB => ?_, by norm_num [oracleLoss]⟩
  have one (x : Bytes) : Costs (fun _ => true.toNat) (call x : P Out) 1 := Costs.call le_rfl
  have calls (a t) : Law.Calls (fun _ => true) (toStmsis .rom true B a t) (n + 3) :=
    costs_iff.1 ((costs_iff.2 (hB _)).bind (b := 3) (fun r => Costs.bind (a := 3) (b := 0)
      (Costs.bind (a := 2) (b := 1) ((one _).bind (fun _ => (one _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
        (fun _ => (one _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl) (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
  have a := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1
  have b := (publishedOnSupport.1 (n + 3) _ calls).1
  linarith

end MoulinTables
