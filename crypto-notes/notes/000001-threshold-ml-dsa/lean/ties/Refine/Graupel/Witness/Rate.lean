import Refine.Graupel.Main
import Refine.Graupel.Witness.RateStatement
import Refine.Graupel.Witness.Signs
import Graupel.Witness.Delivery.Blind
/-! # The premises of the rate can be met -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result
open Graupel.Luck Graupel.Live

/-- The same deployment with a last call that reads the table. -/
def restock (D : Deployment) : Deployment :=
  { D with
    X O := Signs.stocked O (D.X O)
    oracles O := by obtain h := D.oracles O; cases h; constructor <;> assumption
    hashes O := by obtain h := D.hashes O; cases h; constructor <;> assumption
    prfs O := by obtain h := D.prfs O; cases h; constructor <;> assumption
    reports O := D.reports O
    stored O p hT hN hi hA hh := D.stored O p hT hN hi hA hh }

theorem rateMet : RateMet := by
  have h := Main.rate
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  let D := restock (deploymentOf (Joint.circuit E) id reading (Joint.returns E) 2 2 (by decide))
  have pass (T α) : (Joint.copy E).passes ((Joint.copy E).eval T α) := by
    rw [Joint.eval_eq, Joint.passes_iff]; exact all _
  have cor : D.E.Correct (2 ^ (-990 : ℝ)) :=
    le_trans (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (Joint.right E alike r)) right
  have rows : ReadsRows D.E := fun _ _ _ _ _ => pass _ _
  refine ⟨D, ⟨rfl, rfl, hashOf_standard _ _ _, ⟨_, _, _, _, HEq.rfl⟩, pass, cor, rows, by norm_num, le_rfl, ?_, ?_⟩, rfl,
    fun msg hl hh => ?_⟩
  · rw [ENNReal.ofReal_one, show {α : Streams | True} = Set.univ from rfl]
    exact (((unif Streams).toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)).ge
  · have : {x : _root_.Graupel.Keys × Streams | True ∧ ¬ D.E.passes (D.E.eval x.1.table x.2)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.2 (pass _ _)
    rw [this]; simp
  have runs : D.Runs ⟨{0, 1}, 0⟩ ∅ {0} msg := by
    refine ⟨⟨by show #(∅ : Finset Party) < 2; simp, by show 2 ≤ _; decide, ?_, by simp, ?_, hl, hh⟩, fun O pk hA => ?_⟩
    · show ∀ j ∈ ({0, 1} : Finset Party), j.val < 2 ∧ j ∉ (∅ : Finset Party); decide
    · intro a m; rw [mem_singleton.1 m]; show 0 < 7 * (0 + 1); omega
    · exact Signs.stocks O _ pk msg hA
  refine ⟨runs, ?_⟩
  have k := h.1.2.2.1 D _ ∅ {0} msg (2 ^ (-990 : ℝ)) 0 runs (by decide) (by simp) (by positivity) cor rows
  have e : ownTest D.E = fun _ _ => True := funext fun _ => funext fun _ => eq_true (pass _ _)
  have one : batchPasses D.E ⟨{0, 1}, 0⟩ = 1 :=
    (batchPasses_const True fun _ _ => iff_true_intro fun _ _ => pass _ _).trans (by simp)
  have b := all_pass Every.searching (fun _ => trivial) ⟨{0, 1}, 0⟩ 0
  have e' : ownTest Every.searching = fun _ _ => True := rfl
  rw [e'] at b
  rw [e, b.1, b.2, one] at k
  simpa only [Pi.zero_apply, sub_zero, mul_one] using k
end Refine.Graupel.Witness
