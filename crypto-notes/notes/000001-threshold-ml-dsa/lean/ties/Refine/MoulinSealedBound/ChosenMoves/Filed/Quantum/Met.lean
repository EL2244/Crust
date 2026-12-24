import Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum.Statement
import Refine.MoulinSealedBound.ChosenMoves.Witness.Limits
/-! # The premises can be met -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
set_option exponentiation.threshold 2100
theorem met_holds : Met := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨Limits.big, ⟨.ofNat 256⟩, ByteMove.Wit.plainKem, ⟨big_laid, 
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_, fun _ => (by decide : 0 < 128), ByteMove.Wit.plain_fail, plain_spread,
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e), fun ρ h => ?_, rfl, rfl, rfl,
    ⟨⟨big_laid.ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, Limits.big]⟩, by norm_num [own, Limits.big]⟩⟩
  · have := Limits.big_mem hi; have := Limits.big_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · interval_cases ρ
    exacts [⟨Limits.big_card.1, rfl, Limits.big_card.2.2.1⟩, ⟨Limits.big_card.2.1, rfl, Limits.big_card.2.2.2⟩]
end Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum
