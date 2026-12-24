import MoulinTables.Witness.Engine.Honest.Signs
import MoulinTables.Witness.Engine.Honest.OnEngine
import MoulinTables.Witness.Engine.Counted
import MoulinTables.Proof.Engine.Rules
import MoulinTables.Proof.Engine.Values
import MoulinTables.Proof.Engine.LawTouch
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Known
import MoulinTables.Proof.Shifts
import SeedEngine.Proof.Honest

/-! # Honest runs around the engine -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Finset SeedEngine SeedEngine.Setting Frame MoulinTables.Witness

/-- **A batch passes on the functionality.** -/
theorem batch_passes : BatchPasses := batchPasses programGood
/-- **A batch passes on the messages of the engine.** -/
theorem batch_passes_on_engine : PassesOnEngine := passesOnEngine programGood (fun _ F _ _ => setting_ok F) Proof.Honest.passesAlways
/-- **A run on the functionality can sign.** -/
theorem run_signs : SignsOnRuns := signsOnRuns programGood valuesOut lawTouch (closes (verdict coinTail knownErrors) knownErrors shifts)
/-- **On the row 17 of 25 beside 8, with counted circuits and batches of up to 128, an honest run on the functionality can sign,** for each set of
17 signers and each message. The proof takes one slot, and the claim states neither this nor the sizes of digests. -/
theorem row_signs : ∃ F : Frame large, F.most = 128 ∧ (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧
    ∀ C', ∃ X : F.Rules ∅ C', Joined X (2 ^ 256) (MoulinCores.bits 256) ∧ ∀ S : Finset large.Party, #S = 17 → ∀ d msg,
      0 < (func X.profile matching).Pr (signingOn 1 (F.runPorts ∅ C') (coordinator X 1 11 S d msg) msg) := by
  obtain ⟨F, cnt, sz, one, h⟩ := Run.Witness.joined_rows 1 (by simp)
  obtain ⟨plan, -, J⟩ := h fun _ _ _ _ _ => none
  have := Fintype.card_le_one_iff_subsingleton.1 one.le
  exact ⟨F, sz.most, cnt, fun C' => ⟨_, J ∅ C' (empty_subset _), fun S hS d msg => run_signs _ F C' _ _ 1 11 _ S d msg (J ∅ C' (empty_subset _))
    (sz.most ▸ by norm_num) (Subsingleton.elim ..) (Subsingleton.elim ..) (subset_univ _) hS le_rfl (by rw [large, row]) le_rfl (by decide)⟩⟩

end MoulinTables.Run.Honest
