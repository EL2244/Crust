import Aggregate.Main
import Aggregate.More.Proof.Outer
import Aggregate.Unregistered.Statement
open Aggregate.More.Proof

/-! # The aggregate for unregistered keys: the bound -/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)

theorem fits : More.Fits len := by
  have : ∀ b : Cls, ((kindOf More.pinned b).all fun kd => decide (len b ≤ 2 ^ kd.sl)) = true := by decide +kernel
  intro b kd h
  have := this b
  rw [Option.mem_def.1 h] at this
  exact of_decide_eq_true this

theorem hides (test) : digest.gap test ≤ Streams.lweOf (Streams.pairs 1008) test :=
  (Streams.carries (Streams.pairs 1008) Place).2.2.1 test

theorem Proof.headline : Headline := fun F b S U n A hA =>
  (byPosition _ _ _ (form F b S) U A.machine).trans (add_le_add (extraction _ _ _ (form F b S) U A n _
    (extracts F.Ms len fits) hA) (sum_le_sum fun _ _ => add_le_add (add_le_add (hides _) le_rfl) le_rfl))

theorem Proof.headlineQuantum : HeadlineQuantum := by
  intro F b S U W _ N G i g A q d n a e ha he hA M
  exact (Quantum.byPosition G U W N A _ _ q d n (@extractsQuantum F.Ms len fits i g a e ha he) hA).trans
    (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add (add_le_add (hides _) le_rfl) le_rfl))

end Aggregate.Unregistered
