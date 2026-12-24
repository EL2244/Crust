import Refine.Yedoma.Proof.Pool.Rules
import Refine.Yedoma.Proof.Pool.PassesKeeps
import Refine.Yedoma.Proof.Pool.PassesRules
/-! # The invariant of pools, and the rules of the model -/
namespace Refine.Yedoma.Proof

theorem poolKeeps : PoolKeeps := fun _ => ⟨empty_sound, fun _ s => ⟨closeRun_keeps s, fail_keeps s, dropNamed_keeps s,
  fun _ _ _ h => lock_keeps s h, fun _ _ m => pass_keeps s m, claim_sound s, spendGate_sound s,
  fun _ ha st _ f => spendPart_keeps s ha st f⟩⟩

theorem rulesOfModel : RulesOfModel := fun _ _ _ _ _ _ _ carry s r => ⟨closeRun_reads carry s r,
  fun short => (dropNamed_cut s short).reads carry s r (those_named s _) fun _ _ => .rfl,
  fun _ _ _ _ h k => join_reads carry s r h k,
  fun _ _ b' k => ⟨fail_reads r k b', fun _ m u => pass_reads carry s r k m u b'⟩,
  fun _ _ _ ha hg => claim_reads s r ha hg, fun _ _ e => spendPart_reads s r e, fun _ _ e => spendGate_reads s r e⟩

end Refine.Yedoma.Proof
