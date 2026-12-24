import ListChild.GenericOmTerm
import LedgerRules.FactorDepth
/-! The verifier of the list proof factors sums as the history proof's verifier does, so the count 20 is as good as any count from 9 on. -/
namespace StepBounds
open CompiledCircuits
theorem list_eq {β} [o : OpsTransport.Ops β] (v : Nat → Nat → β) : ∀ f, OpsTransport.prts v f = @OmTransport.prts β ⟨o.ad, o.dot, o.mat, o.y, o.mats, o.sk, o.o, o.i, o.d⟩ v f
  | 0 => rfl
  | f + 1 => funext fun T => by rw [OpsTransport.prts, list_eq v f]; rfl
theorem factor_list {β} [OpsTransport.Ops β] (v : Nat → Nat → β) (T) {n} (l : 9 ≤ n) : OpsTransport.prts v n T = OpsTransport.prts v 20 T := by
  rw [list_eq, list_eq]; exact @factor_history β (_) v T n l
theorem factor_list_text (v T) {n} (l : 9 ≤ n) : HiddenChildVerifier.prts v n T = HiddenChildVerifier.prts v 20 T := by
  rw [HiddenChildVerifier.prts_eq, HiddenChildVerifier.prts_eq]; exact factor_list v T l
end StepBounds
