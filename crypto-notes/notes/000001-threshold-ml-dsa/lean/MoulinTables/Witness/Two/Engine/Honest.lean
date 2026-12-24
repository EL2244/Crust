import MoulinTables.Witness.Two.Engine.Passes
import MoulinTables.Witness.Two.Engine.Honest.Point
import MoulinTables.Witness.Two.Engine.Honest.OnEngine
import MoulinTables.Witness.Two.Engine.Honest.Mirror
import MoulinTables.Witness.Two.Engine.Honest.Meets
import MoulinTables.Witness.Two.Engine.Honest.MailBatch
import MoulinTables.Proof.Two.Engine.Rules
import MoulinTables.Proof.Two.Engine.Values
import MoulinTables.Proof.Two.Engine.LawTouch
import SeedEngine.Proof.Honest

/-! # Honest runs around the engine, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Finset SeedEngine Passes
open MoulinTables.Two.Witness (large middle rows_ok)

theorem streams_wanted : Wanted := wanted lawTouch (Two.verdict coinTail) Two.knownErrors
/-- **A batch passes on the functionality.** -/
theorem batch_passes : BatchPasses := batchPasses programGood
/-- **A batch passes on the messages of the engine.** -/
theorem batch_passes_on_engine : PassesOnEngine := passesOnEngine programGood (fun _ F _ _ => setting_ok F) Proof.Honest.passesAlways
/-- **The run on the functionality signs whenever the tests pass.** -/
theorem signs_when : SignsWhenOnRuns := signsWhen_of (prepares programGood) (gives valuesOut) sameLaw serving
/-- **After the batch the run is that of the game on messages.** -/
theorem after_the_batch : AfterBatch := afterBatch_of (prepares programGood) (gives valuesOut) sameLaw serving
/-- **All tests can pass together, and a refusal can occur.** -/
theorem tests_met : TestsMet := testsMet_of (prepares programGood) (gives valuesOut) streams_wanted sameLaw serving meets
/-- **A run on the functionality can sign.** -/
theorem run_signs : SignsOnRuns := signsOnRuns_of tests_met
/-- **A run on the messages of the engine can sign.** -/
theorem run_signs_on_engine : SignsOnEngine :=
  signsOnEngine_of streams_wanted reaches serving meets (mails programGood (fun _ F _ _ => setting_ok F) valuesShown (gives valuesOut))
theorem runs : Runs' := ⟨batch_passes_on_engine, run_signs, run_signs_on_engine, tests_met⟩
/-- **On the rows 17 of 25 beside 8 and 7 of 10 beside 3,** on one slot and on nine or four, a deployment meets the premises, passes full batches and signs. -/
theorem rows_work : ∀ x ∈ [(large, 1), (large, 9), (middle, 1), (middle, 4)], Works x.1 x.2 := by
  have a := (rows_of runs).1 _ rows_ok.1; have b := (rows_of runs).2 _ rows_ok.2.1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at a b ⊢
  exact ⟨a.1, a.2, b.1, b.2⟩
/-- **The same at the widths of chains that fit,** so that all premises of `DeployedBound` hold there. The runs draw exact noise at these widths. -/
theorem rows_work_chained : ∀ x ∈ [(large, 1), (large, 9), (middle, 1), (middle, 4)], ∃ d : Chains, ChainsFit d ∧
    Works { x.1 with dev := devs x.1.row.n d } x.2 := by
  obtain ⟨d, fit, ok⟩ := MoulinTables.Witness.chains_serve.2 large rows_ok.1
  obtain ⟨d', fit', ok'⟩ := MoulinTables.Witness.chains_serve.2 middle rows_ok.2.1
  have a := (rows_of runs).1 _ ok; have b := (rows_of runs).2 _ ok'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at a b ⊢
  exact ⟨⟨d, fit, a.1⟩, ⟨d, fit, a.2⟩, ⟨d', fit', b.1⟩, d', fit', b.2⟩

end MoulinTables.Two.Run.Honest
