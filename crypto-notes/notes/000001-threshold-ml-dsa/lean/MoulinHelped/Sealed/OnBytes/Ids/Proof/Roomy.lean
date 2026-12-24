import MoulinHelped.Sealed.OnBytes.Ids.Statement
import MoulinHelped.Sealed.OnBytes.Witness.Met
/-! # The sizes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Ids
open Classical Finset Common Common.Threshold MoulinMajority Moulin.Proof
set_option exponentiation.threshold 6000
def larger : Setup := { large with maxRuns := 2 ^ 66 }
theorem roomy_holds : Roomy := by
  have ok : larger.Ok := large_ok
  let N : Setting larger Unit := ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, apart_bytes.choose, fun _ => []⟩
  refine ⟨larger, N, (congrArg card large_all).trans (by rw [card_univ, Fintype.card_fin]; rfl), ⟨ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, larger, large]⟩, apart_bytes.choose_spec _ _ ok rfl, by norm_num [loss, larger, large], ?_⟩
  unfold addedTerm own secrets
  dsimp only [Gains.counted, larger, large]
  norm_num
end MoulinHelped.Sealed.OnBytes.Ids
