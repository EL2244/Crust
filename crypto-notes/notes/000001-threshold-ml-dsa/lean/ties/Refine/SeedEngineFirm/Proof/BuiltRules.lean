import Refine.SeedEngineFirm.Proof.BuiltRules.Batch
import Refine.SeedEngineFirm.Proof.BuiltRules.Drafts
/-! # Built plans keep the rules that the claims on honest parties take -/
namespace Refine.SeedEngineFirm.Builder

theorem batchRules : BatchRules := Tidy.batch_rules
theorem runRules : RunRules := Tidy.run_rules
theorem draftRules : DraftRules := Tidy.draft_rules

end Refine.SeedEngineFirm.Builder
