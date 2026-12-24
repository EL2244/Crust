import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.CorruptLock
import MoulinHelped.Witness.Runs.ReadyAll
import MoulinHelped.Witness.Specs.WitSpec
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

def duoC : Setup := ⟨3, 64, 1, 1, 0, 32, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩

theorem duoC_on0 : duoC.members 0 = univ := by ext j; simp [Setup.members, duoC]
theorem duoC_onne {ρ : ℕ} (h : ρ ≠ 0) : duoC.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem duoC_ok : duoC.Ok := by
  refine ⟨fun j => ⟨by simp [duoC], by have := j.2; simp only [duoC] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [duoC])
  · by_cases h : ρ = 0
    · subst h; right; rw [duoC_on0]; exact ⟨by simp [duoC], by show 3 ≤ #(univ : Finset (Fin 3)); simp, rfl⟩
    · left; exact duoC_onne h
theorem duoC_duo : Duo duoC := ⟨duoC_ok, rfl, duoC_on0, rfl, rfl, fun _ => rfl⟩
theorem duoC_C : duoC.corrupt = {⟨0, by show 0 < 3; norm_num⟩} := rfl

abbrev mkC : Task duoC := .keygen 0
theorem mkC_ok : mkC.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (duoC.members 0).Nonempty; rw [duoC_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duoC.minBatch 0 ≤ #(duoC.members 0); rw [duoC_on0]; show 3 ≤ #(univ : Finset (Fin 3)); simp
theorem mkC_hon : Witness.hon mkC = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  show duoC.members 0 \ duoC.corrupt = _; rw [duoC_on0, duoC_C]; decide

end MoulinHelped.Fast.Witness
